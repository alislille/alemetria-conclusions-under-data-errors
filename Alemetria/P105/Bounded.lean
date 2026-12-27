module
-- Алеметрия / Alemetria · интеграция 0.1
-- Автор исследования: A.V.Blinkova.
-- © 2026 A.V.Blinkova — оригинальные исследовательские материалы.
-- Исходные извещения сохраняются; новой лицензии не предоставлено.
-- См. evidence/Vendor_sources.tsv, исходный пакет и покрытие для ID деклараций.
public import Alemetria.P105.Faults
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! P105/6, independent errors: count distinct positions, not distinct sources. -/
namespace Alemetria.P105
open scoped Classical
variable {I P H D : Type} {A : I → Type}

def bounded [Fintype P] (P' : Set P) (t : ℕ) : Prop := P'.toFinset.card ≤ t

def independent (P : Type) [Fintype P] (t : ℕ) : Faults P where
  sets := {U | bounded U t}
  live := ⟨∅, by
    rw [Set.mem_ofPred_eq]
    unfold bounded
    rw [@Set.toFinset_empty, Finset.card_empty]
    exact Nat.zero_le t⟩

theorem bounded_coe [Fintype P] (U : Finset P) (t : ℕ) :
    bounded (↑U : Set P) t ↔ U.card ≤ t := by
  unfold bounded
  apply iff_of_eq
  apply congrArg (fun n => n ≤ t)
  apply congrArg Finset.card
  apply Finset.ext
  intro j
  simp

theorem cover_two [Fintype P] (S : Set P) (t : ℕ) :
    (∃ U ∈ (independent P t).sets, ∃ V ∈ (independent P t).sets, S ⊆ U ∪ V) ↔
      S.toFinset.card ≤ 2 * t := by
  constructor
  · rintro ⟨U, hu, V, hv, h⟩
    change U.toFinset.card ≤ t at hu
    change V.toFinset.card ≤ t at hv
    have h' : S.toFinset ⊆ U.toFinset ∪ V.toFinset := by
      intro j hj
      exact Finset.mem_union.mpr ((h (Set.mem_toFinset.mp hj)).imp
        Set.mem_toFinset.mpr Set.mem_toFinset.mpr)
    have hle := (Finset.card_le_card h').trans (Finset.card_union_le _ _)
    omega
  · intro h
    obtain ⟨U, hu, hU⟩ := Finset.exists_subset_card_eq (Nat.min_le_right t S.toFinset.card)
    let V := S.toFinset \ U
    have hV : V.card = S.toFinset.card - U.card := Finset.card_sdiff_of_subset hu
    refine ⟨↑U, ?_, ↑V, ?_, ?_⟩
    · apply (bounded_coe U t).mpr
      omega
    · apply (bounded_coe V t).mpr
      omega
    · intro i hi
      by_cases hi' : i ∈ U
      · exact .inl hi'
      · exact .inr (Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr hi, hi'⟩)

theorem independent_conf [Fintype P] (p : P → I) (E : Set P) (t : ℕ) (x z : Word A) :
    Conf (errorChannel A p E (independent P t)) x z ↔
      ((p ⁻¹' diff x z) ∩ E).toFinset.card ≤ 2 * t := by
  rw [error_conf, cover_two]
  apply iff_of_eq
  apply congrArg (fun n => n ≤ 2 * t)
  apply congrArg Finset.card
  apply Finset.ext
  intro j
  simp

noncomputable def multiplicity [Fintype P] (p : P → I) (E : Set P) (i : I) : ℕ :=
  (E.toFinset.filter fun j => p j = i).card

theorem count_positions [Fintype P] [Fintype I] (p : P → I) (E : Set P) (S : Set I) :
    ((p ⁻¹' S) ∩ E).toFinset.card = ∑ i ∈ S.toFinset, multiplicity p E i := by
  have hm : Set.MapsTo p ↑((p ⁻¹' S) ∩ E).toFinset ↑S.toFinset := by
    intro j hj
    exact Set.mem_toFinset.mpr (Set.mem_toFinset.mp hj).1
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro i hi
  unfold multiplicity
  apply congrArg Finset.card
  apply Finset.ext
  intro j
  simp only [Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · exact fun h => ⟨h.1.2, h.2⟩
  · rintro ⟨he, h⟩
    exact ⟨⟨h.symm ▸ Set.mem_toFinset.mp hi, he⟩, h⟩

theorem independent_verdict [Fintype P] [Fintype I]
    (p : P → I) (E : Set P) (t : ℕ) (w : Catalog H A) (F : H → D) :
    Robust (errorChannel A p E (independent P t)) w F ↔
      ∀ a b, F a ≠ F b →
        2 * t + 1 ≤ ∑ i ∈ (diff (w a) (w b)).toFinset, multiplicity p E i := by
  rw [robust_iff]
  simp only [Separated, Clash, independent_conf, count_positions, not_le]
  rfl
end Alemetria.P105
