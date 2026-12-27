module
-- Алеметрия / Alemetria · интеграция 0.1
-- Автор исследования: A.V.Blinkova.
-- © 2026 A.V.Blinkova — оригинальные исследовательские материалы.
-- Исходные извещения сохраняются; новой лицензии не предоставлено.
-- См. evidence/Vendor_sources.tsv, исходный пакет и покрытие для ID деклараций.
public import Alemetria.P105.Model

@[expose] public section

/-! P105/1–2: minimal differences, recovery from G, decision and sufficiency. -/
namespace Alemetria.P105
variable {I : Type} {A : I → Type} {Y H D : Type}

def Diffs (w : Catalog H A) (R : H → H → Prop) : Set (Set I) :=
  {S | ∃ h k, R h k ∧ diff (w h) (w k) = S}

def Minima (B : Set (Set I)) : Set (Set I) :=
  {S | S ∈ B ∧ ∀ T ∈ B, T ⊆ S → S ⊆ T}

def MaxOutside (G : Set (Set I)) (E : Set I) : Prop :=
  E ∉ G ∧ ∀ U, U ∉ G → E ⊆ U → U ⊆ E

def Recover (G : Set (Set I)) : Set (Set I) := {S | MaxOutside G Sᶜ}

theorem agree_iff (E : Set I) (x z : Word A) : Agree E x z ↔ diff x z ⊆ Eᶜ := by
  constructor
  · exact fun h i hi he => hi (h i he)
  · intro h i he
    by_contra hn
    exact h hn he

theorem disagree_iff (E : Set I) (x z : Word A) :
    ¬ Agree E x z ↔ ∃ i ∈ E, i ∈ diff x z := by
  constructor
  · intro h
    by_contra ht
    exact h fun i hi => by
      by_contra hn
      exact ht ⟨i, hi, hn⟩
  · rintro ⟨i, hi, hd⟩ ha
    exact hd (ha i hi)

theorem gamma_hits (E : Set I) (w : Catalog H A) (F : H → D) :
    E ∈ Gamma w F ↔ ∀ S ∈ Diffs w (Clash F), (E ∩ S).Nonempty := by
  rw [gamma_good]
  constructor
  · rintro h S ⟨a, b, hne, rfl⟩
    obtain ⟨i, he, hi⟩ := (disagree_iff E _ _).mp (h a b hne)
    exact ⟨i, he, hi⟩
  · intro h a b hne
    obtain ⟨i, he, hi⟩ := h _ ⟨a, b, hne, rfl⟩
    exact (disagree_iff E _ _).mpr ⟨i, he, hi⟩

theorem insufficient_iff (w : Catalog H A) (R : H → H → Prop) (E : Set I) :
    E ∉ Good w R ↔ ∃ S ∈ Diffs w R, S ⊆ Eᶜ := by
  constructor
  · intro hg
    by_contra hh
    exact hg fun h k hc ha => hh ⟨_, ⟨h, k, hc, rfl⟩, (agree_iff E _ _).mp ha⟩
  · rintro ⟨_, ⟨h, k, hc, rfl⟩, hs⟩ hg
    exact hg h k hc ((agree_iff E _ _).mpr hs)

theorem recover_good (w : Catalog H A) (R : H → H → Prop) :
    Recover (Good w R) = Minima (Diffs w R) := by
  apply Set.ext
  intro S
  have out : ∀ T ∈ Diffs w R, Tᶜ ∉ Good w R := by
    intro T ht
    exact (insufficient_iff w R Tᶜ).mpr ⟨T, ht, by rw [compl_compl]⟩
  constructor
  · rintro ⟨hs, hm⟩
    obtain ⟨T, ht, hts⟩ := (insufficient_iff w R Sᶜ).mp hs
    rw [compl_compl] at hts
    have hm' : ∀ U ∈ Diffs w R, U ⊆ S → S ⊆ U := by
      intro U hu hus
      exact Set.compl_subset_compl.mp (hm Uᶜ (out U hu) (Set.compl_subset_compl.mpr hus))
    exact ⟨(hts.antisymm (hm' T ht hts)) ▸ ht, hm'⟩
  · rintro ⟨hs, hm⟩
    refine ⟨out S hs, ?_⟩
    intro U hu hsu
    obtain ⟨T, ht, htu⟩ := (insufficient_iff w R U).mp hu
    have hts := htu.trans (Set.compl_subset_comm.mp hsu)
    exact Set.subset_compl_comm.mpr ((hm T ht hts).trans htu)

theorem recover_gamma (w : Catalog H A) (F : H → D) :
    Recover (Gamma w F) = Minima (Diffs w (Clash F)) := by
  rw [gamma_good, recover_good]

theorem minima_antichain {B : Set (Set I)} {S T : Set I}
    (hs : S ∈ Minima B) (ht : T ∈ Minima B) (hst : S ⊆ T) : S = T :=
  hst.antisymm (ht.2 S hs.1 hst)

theorem below_minimum [Finite I] {B : Set (Set I)} {S : Set I} (hs : S ∈ B) :
    ∃ T ∈ Minima B, T ⊆ S := by
  classical
  let := Fintype.ofFinite I
  let C : Set (Set I) := {T | T ∈ B ∧ T ⊆ S}
  have hC : C.toFinset.Nonempty := ⟨S, Set.mem_toFinset.mpr ⟨hs, Set.Subset.rfl⟩⟩
  obtain ⟨T, ht, hmin⟩ := Finset.exists_min_image C.toFinset (fun T => T.toFinset.card) hC
  obtain ⟨htb, hts⟩ := Set.mem_toFinset.mp ht
  refine ⟨T, ⟨htb, ?_⟩, hts⟩
  intro U hu hut
  by_contra htu
  have hu' := hmin U (Set.mem_toFinset.mpr ⟨hu, hut.trans hts⟩)
  exact Nat.not_lt_of_le hu' (Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr ⟨hut, htu⟩))

theorem separated_iff_min [Finite I] {K : Channel A Y} {L : Set (Set I)}
    (low : Lower L) (rep : Represents K L) (w : Catalog H A) (R : H → H → Prop) :
    Separated K w R ↔ Minima (Diffs w R) ∩ L = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h S hS
    obtain ⟨a, b, hc, rfl⟩ := hS.1.1
    exact h a b hc ((rep _ _).mpr hS.2)
  · intro h a b hc hconf
    obtain ⟨T, ht, htd⟩ :=
      below_minimum (B := Diffs w R) (S := diff (w a) (w b)) ⟨a, b, hc, rfl⟩
    exact h T ⟨ht, low htd ((rep _ _).mp hconf)⟩

theorem robust_iff_min [Finite I] {K : Channel A Y} {L : Set (Set I)}
    (low : Lower L) (rep : Represents K L) (w : Catalog H A) (F : H → D) :
    Robust K w F ↔ Minima (Diffs w (Clash F)) ∩ L = ∅ := by
  rw [robust_iff, separated_iff_min low rep]

theorem sufficiency [Finite I] {K : Channel A Y} (h : Criterion K) : Determined K := by
  obtain ⟨L, low, rep⟩ := h
  refine ⟨fun G => Recover G ∩ L = ∅, ?_⟩
  intro H D _ w F
  simp only [recover_gamma]
  exact robust_iff_min low rep w F

theorem constant_case (K : Channel A Y) (w : Catalog H A) (F : H → D)
    (h : ∀ a b, F a = F b) :
    Gamma w F = Set.univ ∧ Minima (Diffs w (Clash F)) = ∅ ∧ Robust K w F := by
  refine ⟨Set.eq_univ_of_forall (fun _ a b _ => h a b), ?_, (robust_iff K w F).mpr ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro S hs
    obtain ⟨a, b, hc, _⟩ := hs.1
    exact hc (h a b)
  · exact fun a b hc => (hc (h a b)).elim

theorem duplicate_case (K : Channel A Y) (w : Catalog H A) (F : H → D)
    (a b : H) (he : w a = w b) (hc : F a ≠ F b) :
    Gamma w F = ∅ ∧ Minima (Diffs w (Clash F)) = {∅} ∧ ¬ Robust K w F := by
  have h0 : (∅ : Set I) ∈ Diffs w (Clash F) := ⟨a, b, hc, (diff_empty_iff _ _).mpr he⟩
  refine ⟨?_, ?_, ?_⟩
  · exact Set.eq_empty_iff_forall_notMem.mpr
      (fun _ h => hc (h a b fun i _ => congrFun he i))
  · apply Set.ext
    intro S
    constructor
    · intro hs
      exact (hs.2 ∅ h0 (Set.empty_subset S)).antisymm (Set.empty_subset S)
    · rintro (rfl : S = ∅)
      exact ⟨h0, fun T _ _ => Set.empty_subset T⟩
  · intro h
    apply (robust_iff K w F).mp h a b hc
    rw [he]
    exact conf_refl K _
end Alemetria.P105
