module
public import Alemetria.P105.Necessity

@[expose] public section

/-! P105/3–5: exact two-row test and a sharp example requiring three histories. -/
namespace Alemetria.P105
variable {I : Type} {A : I → Type} {Y H D : Type}

theorem diff_swap (x z : Word A) : diff x z = diff z x :=
  Set.ext fun _ => ne_comm

theorem distinct_pairs_small (e : H ↪ Fin 2) {a b c d : H} (hab : a ≠ b) (hcd : c ≠ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have p : ∀ i j k l : Fin 2, i ≠ j → k ≠ l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by decide
  rcases p (e a) (e b) (e c) (e d) (e.injective.ne hab) (e.injective.ne hcd)
    with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact .inl ⟨e.injective h, e.injective h'⟩
  · exact .inr ⟨e.injective h, e.injective h'⟩

theorem small_recover (e : H ↪ Fin 2) (w : Catalog H A) (F : H → D) :
    Recover (Gamma w F) = Diffs w (Clash F) := by
  rw [recover_gamma]
  apply Set.ext
  intro S
  constructor
  · exact fun hs => hs.1
  · intro hs
    refine ⟨hs, ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := hs
    rintro T ⟨c, d, hcd, rfl⟩ _
    have hab' : a ≠ b := fun h => hab (congrArg F h)
    have hcd' : c ≠ d := fun h => hcd (congrArg F h)
    rcases distinct_pairs_small e hab' hcd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Set.Subset.rfl
    · exact (diff_swap _ _).subset

theorem small_robust {K : Channel A Y} (h : Homogeneous K)
    (e : H ↪ Fin 2) (w : Catalog H A) (F : H → D) :
    Robust K w F ↔ Recover (Gamma w F) ∩ ObservedSupports K = ∅ := by
  rw [small_recover e, robust_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro hr S ⟨⟨a, b, hc, rfl⟩, ho⟩
    exact hr a b hc ((homogeneous_rep h _ _).mpr ho)
  · intro hr a b hc hconf
    exact hr _ ⟨⟨a, b, hc, rfl⟩, (homogeneous_rep h _ _).mp hconf⟩

/-- Includes constant targets, empty histories, and comparisons of different sizes. -/
def SmallTransfer (K : Channel A Y) : Prop :=
  ∀ {H H' D D' : Type} (_ : H ↪ Fin 2) (_ : H' ↪ Fin 2)
    (w : Catalog H A) (F : H → D) (v : Catalog H' A) (F' : H' → D'),
    Gamma w F = Gamma v F' → (Robust K w F ↔ Robust K v F')

theorem small_transfer {K : Channel A Y} (h : Homogeneous K) : SmallTransfer K := by
  intro H H' D D' e e' w F v F' hg
  rw [small_robust h e, small_robust h e', hg]

theorem no_two_of_small {K : Channel A Y} (h : SmallTransfer K) : ¬ Witness K 2 := by
  rintro ⟨w, v, hg, hw, hv⟩
  exact hv ((h (Function.Embedding.refl _) (Function.Embedding.refl _) w _ v _ hg).mp hw)

theorem two_test_iff (K : Channel A Y) : ¬ Witness K 2 ↔ Homogeneous K :=
  ⟨two_test, fun h => no_two_of_small (small_transfer h)⟩

theorem one_history (K : Channel A Y) [Subsingleton H] (w : Catalog H A) (F : H → D) :
    Robust K w F :=
  (constant_case K w F (fun a b => congrArg F (Subsingleton.elim a b))).2.2

/-- P105/3 example. A single named ternary coordinate; 0 and 1 coincide at output. -/
def ternary : Channel (fun _ : Unit => Fin 3) Bool where
  out x := {decide (x () = 2)}
  live _ := ⟨_, rfl⟩

theorem ternary_witness : Witness ternary 2 := by
  let x : Unit → Fin 3 := fun _ => 0
  let u : Unit → Fin 3 := fun _ => 1
  let v : Unit → Fin 3 := fun _ => 2
  have hd : diff (A := fun _ : Unit => Fin 3) x v = diff x u := by
    apply Set.ext
    intro i
    exact iff_of_true (by change (0 : Fin 3) ≠ 2; decide)
      (by change (0 : Fin 3) ≠ 1; decide)
  refine ⟨_, _, pair_equal hd, (pair_robust ternary x v).mpr ?_, ?_⟩
  · rintro ⟨y, hy, hy'⟩
    exact Bool.false_ne_true ((show y = false from hy).symm.trans hy')
  · exact fun hr => (pair_robust ternary x u).mp hr ⟨false, rfl, rfl⟩

abbrev BitAlphabet (_ : Bool) := Bool
abbrev Bits := Word BitAlphabet

def flip (x : Bits) : Bits := fun i => !(x i)

def commonFault : Channel BitAlphabet Bits where
  out x := {y | y = x ∨ y = flip x}
  live x := ⟨x, .inl rfl⟩

theorem flip_twice (x : Bits) : flip (flip x) = x := funext fun i => Bool.not_not (x i)

theorem conf_flip (x z : Bits) : Conf commonFault x z ↔ x = z ∨ x = flip z := by
  constructor
  · rintro ⟨y, (rfl | rfl), h⟩
    · exact h
    · rcases h with h | h
      · exact .inr ((flip_twice x).symm.trans (congrArg flip h))
      · exact .inl (((flip_twice x).symm.trans (congrArg flip h)).trans (flip_twice z))
  · rintro (h | h)
    · exact ⟨x, .inl rfl, .inl h⟩
    · exact ⟨x, .inl rfl, .inr h⟩

theorem common_support (x z : Bits) :
    Conf commonFault x z ↔ diff x z = ∅ ∨ diff x z = Set.univ := by
  rw [conf_flip, diff_empty_iff, Set.eq_univ_iff_forall]
  apply or_congr Iff.rfl
  constructor
  · rintro rfl i
    change (!z i) ≠ z i
    cases z i <;> decide
  · intro h
    exact funext fun i => Bool.eq_not_of_ne (h i)

theorem common_small : SmallTransfer commonFault := by
  apply small_transfer
  intro x z u v hd
  rw [common_support, common_support, hd]

def bit00 : Bits := fun _ => false
def bit10 : Bits := fun i => !i
def bit11 : Bits := fun _ => true

theorem common_gamma (E : Set Bool) :
    (E ∈ Gamma (triple bit00 bit10 bit10) (labels 3) ↔ false ∈ E) ∧
    (E ∈ Gamma (triple bit00 bit10 bit11) (labels 3) ↔ false ∈ E) := by
  have g : ¬ Agree E bit00 bit10 ↔ false ∈ E := by
    constructor
    · intro h
      by_contra hn
      apply h
      intro i hi
      cases i
      · exact (hn hi).elim
      · rfl
    · exact fun h ha => Bool.false_ne_true (ha false h)
  rw [triple_gamma, triple_gamma, g]
  exact ⟨and_self_iff, ⟨fun h => h.1, fun h => ⟨h, fun ha => Bool.false_ne_true (ha false h)⟩⟩⟩

theorem common_verdict :
    Robust commonFault (triple bit00 bit10 bit10) (labels 3) ∧
    ¬ Robust commonFault (triple bit00 bit10 bit11) (labels 3) := by
  have hn : ¬ Conf commonFault bit00 bit10 := by
    rw [conf_flip]
    rintro (h | h)
    · exact Bool.false_ne_true (congrFun h false)
    · exact Bool.false_ne_true (congrFun h true)
  have hc : Conf commonFault bit00 bit11 := ⟨bit00, .inl rfl, .inr rfl⟩
  exact ⟨(triple_robust _ _ _ _).mpr ⟨hn, hn⟩, fun hr =>
    ((triple_robust _ _ _ _).mp hr).2 hc⟩

theorem sharp_three : SmallTransfer commonFault ∧ ¬ Witness commonFault 2 ∧
    Witness commonFault 3 ∧ ¬ Determined commonFault := by
  have h3 : Witness commonFault 3 :=
    ⟨_, _, Set.ext (fun E => (common_gamma E).1.trans (common_gamma E).2.symm), common_verdict⟩
  exact ⟨common_small, no_two_of_small common_small, h3,
    fun hd => no_fixed_witness (transfer_fixed (determined_transfer hd)) 3 h3⟩
end Alemetria.P105
