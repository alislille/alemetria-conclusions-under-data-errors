module
public import Alemetria.P105.Support

@[expose] public section

/-! P105/3–4. Universal tests with exactly the same named histories and targets. -/
namespace Alemetria.P105
variable {I : Type} {A : I → Type} {Y H D : Type}

def labels (n : ℕ) (i : Fin n) : Bool := if i.val = 0 then false else true

def pair (x z : Word A) (i : Fin 2) : Word A := if i = 0 then x else z

def triple (x u v : Word A) (i : Fin 3) : Word A :=
  if i = 0 then x else if i = 1 then u else v

def Witness (K : Channel A Y) (n : ℕ) : Prop :=
  ∃ w v : Catalog (Fin n) A, Gamma w (labels n) = Gamma v (labels n) ∧
    Robust K w (labels n) ∧ ¬ Robust K v (labels n)

theorem labels_clash {n : ℕ} (i j : Fin (n + 1)) :
    labels (n+1) i ≠ labels (n+1) j ↔ (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [labels, hi, hj] at *

theorem star_gamma {n : ℕ} (w : Catalog (Fin (n+1)) A) (E : Set I) :
    E ∈ Gamma w (labels (n+1)) ↔ ∀ j, j ≠ 0 → ¬ Agree E (w 0) (w j) := by
  constructor
  · intro hg j hj ha
    exact (labels_clash 0 j).mpr (.inl ⟨rfl, hj⟩) (hg 0 j ha)
  · intro h i j ha
    by_contra hn
    rcases (labels_clash i j).mp hn with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
    · exact h j hj ha
    · exact h i hi (fun k hk => (ha k hk).symm)

theorem star_robust {n : ℕ} (K : Channel A Y) (w : Catalog (Fin (n+1)) A) :
    Robust K w (labels (n+1)) ↔ ∀ j, j ≠ 0 → ¬ Conf K (w 0) (w j) := by
  rw [robust_iff]
  constructor
  · intro hs j hj
    exact hs 0 j ((labels_clash 0 j).mpr (.inl ⟨rfl, hj⟩))
  · intro h i j hc hconf
    rcases (labels_clash i j).mp hc with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
    · exact h j hj hconf
    · exact h i hi (conf_symm hconf)

theorem pair_gamma (x z : Word A) (E : Set I) :
    E ∈ Gamma (pair x z) (labels 2) ↔ ¬ Agree E x z := by
  rw [star_gamma]
  constructor
  · intro h
    exact h 1 (by decide)
  · intro h j hj
    simpa only [pair, ite_eq_left rfl, ite_eq_right hj]

theorem pair_robust (K : Channel A Y) (x z : Word A) :
    Robust K (pair x z) (labels 2) ↔ ¬ Conf K x z := by
  rw [star_robust]
  constructor
  · intro h
    exact h 1 (by decide)
  · intro h j hj
    simpa only [pair, ite_eq_left rfl, ite_eq_right hj]

theorem triple_gamma (x u v : Word A) (E : Set I) :
    E ∈ Gamma (triple x u v) (labels 3) ↔ ¬ Agree E x u ∧ ¬ Agree E x v := by
  rw [star_gamma]
  constructor
  · intro h
    exact ⟨h 1 (by decide), h 2 (by decide)⟩
  · rintro ⟨hu, hv⟩ j hj
    rcases (show j = 1 ∨ j = 2 from (by decide : ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2) j hj) with rfl | rfl
    · exact hu
    · exact hv

theorem triple_robust (K : Channel A Y) (x u v : Word A) :
    Robust K (triple x u v) (labels 3) ↔ ¬ Conf K x u ∧ ¬ Conf K x v := by
  rw [star_robust]
  constructor
  · intro h
    exact ⟨h 1 (by decide), h 2 (by decide)⟩
  · rintro ⟨hu, hv⟩ j hj
    rcases (show j = 1 ∨ j = 2 from (by decide : ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2) j hj) with rfl | rfl
    · exact hu
    · exact hv

theorem pair_equal {x z u v : Word A} (he : diff x z = diff u v) :
    Gamma (pair x z) (labels 2) = Gamma (pair u v) (labels 2) := by
  apply Set.ext
  intro E
  rw [pair_gamma, pair_gamma, agree_iff, agree_iff, he]

theorem triple_equal {x u v : Word A} (hs : diff x u ⊆ diff x v) :
    Gamma (triple x u u) (labels 3) = Gamma (triple x u v) (labels 3) := by
  apply Set.ext
  intro E
  rw [triple_gamma, triple_gamma, agree_iff, agree_iff]
  exact ⟨fun h => ⟨h.1, fun hv => h.1 (hs.trans hv)⟩, fun h => ⟨h.1, h.1⟩⟩

theorem two_test {K : Channel A Y} (h : ¬ Witness K 2) : Homogeneous K := by
  intro x z u v hd
  constructor
  · intro hx
    by_contra hu
    exact h ⟨_, _, pair_equal hd.symm, (pair_robust K u v).mpr hu,
      fun hr => (pair_robust K x z).mp hr hx⟩
  · intro hu
    by_contra hx
    exact h ⟨_, _, pair_equal hd, (pair_robust K x z).mpr hx,
      fun hr => (pair_robust K u v).mp hr hu⟩

theorem three_witness {K : Channel A Y} {x u v : Word A}
    (hs : diff x u ⊆ diff x v) (hu : ¬ Conf K x u) (hv : Conf K x v) : Witness K 3 :=
  ⟨_, _, triple_equal hs, (triple_robust K x u u).mpr ⟨hu, hu⟩,
    fun hr => ((triple_robust K x u v).mp hr).2 hv⟩

theorem realize [∀ i, Nontrivial (A i)] (x : Word A) (T : Set I) :
    ∃ z, diff x z = T := by
  classical
  let alt : Word A := fun i => (exists_ne (x i)).choose
  refine ⟨fun i => if i ∈ T then alt i else x i, ?_⟩
  apply Set.ext
  intro i
  change (x i ≠ if i ∈ T then alt i else x i) ↔ _
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi]
    exact iff_of_true (Ne.symm (exists_ne (x i)).choose_spec) hi
  · rw [ite_eq_right hi]
    exact iff_of_false (fun h => h rfl) hi

def ObservedSupports (K : Channel A Y) : Set (Set I) :=
  {S | ∃ x z, diff x z = S ∧ Conf K x z}

theorem homogeneous_rep {K : Channel A Y} (h : Homogeneous K) :
    Represents K (ObservedSupports K) := by
  intro x z
  constructor
  · exact fun hc => ⟨x, z, rfl, hc⟩
  · rintro ⟨u, v, he, hc⟩
    exact (h u v x z he).mp hc

theorem three_test [∀ i, Nontrivial (A i)] {K : Channel A Y}
    (h3 : ¬ Witness K 3) : Lower (ObservedSupports K) := by
  rintro S T hs ⟨x, v, rfl, hv⟩
  obtain ⟨u, hu⟩ := realize x S
  refine ⟨x, u, hu, ?_⟩
  by_contra hn
  exact h3 (three_witness (hu ▸ hs : diff x u ⊆ diff x v) hn hv)

theorem no_fixed_witness {K : Channel A Y} (h : FixedTransfer K) (n : ℕ) :
    ¬ Witness K n := by
  rintro ⟨w, v, hg, hw, hv⟩
  exact hv ((h w v _ hg).mp hw)

theorem necessity_tests [∀ i, Nontrivial (A i)] {K : Channel A Y}
    (h2 : ¬ Witness K 2) (h3 : ¬ Witness K 3) : Criterion K :=
  ⟨ObservedSupports K, three_test h3, homogeneous_rep (two_test h2)⟩

theorem necessity [∀ i, Nontrivial (A i)] {K : Channel A Y} (h : FixedTransfer K) :
    Criterion K := necessity_tests (no_fixed_witness h 2) (no_fixed_witness h 3)

theorem p105 [Finite I] [∀ i, Nontrivial (A i)] (K : Channel A Y) :
    Determined K ↔ Criterion K :=
  ⟨fun h => necessity (transfer_fixed (determined_transfer h)), sufficiency⟩

theorem p105_transfer [Finite I] [∀ i, Nontrivial (A i)] (K : Channel A Y) :
    Transfer K ↔ Criterion K :=
  ⟨fun h => necessity (transfer_fixed h), fun h => determined_transfer (sufficiency h)⟩

theorem p105_fixed [Finite I] [∀ i, Nontrivial (A i)] (K : Channel A Y) :
    FixedTransfer K ↔ Criterion K :=
  ⟨necessity, fun h => transfer_fixed (determined_transfer (sufficiency h))⟩

theorem failure_iff_witness [Finite I] [∀ i, Nontrivial (A i)] (K : Channel A Y) :
    ¬ Determined K ↔ Witness K 2 ∨ Witness K 3 := by
  constructor
  · intro hf
    by_contra hw
    exact hf (sufficiency (necessity_tests (fun w => hw (.inl w)) (fun w => hw (.inr w))))
  · intro hw hd
    have h := no_fixed_witness (transfer_fixed (determined_transfer hd))
    exact hw.elim (h 2) (h 3)
end Alemetria.P105
