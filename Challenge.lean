module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Alemetria.P105
variable {I : Type} {A : I → Type} {Y H B P : Type}
open scoped Classical
abbrev Word {I : Type} (A : I → Type) := (i : I) → A i

abbrev Catalog (H : Type) {I : Type} (A : I → Type) := H → Word A

structure Channel {I : Type} (A : I → Type) (Y : Type) where
  out : Word A → Set Y
  live : ∀ x, (out x).Nonempty

def diff (x z : Word A) : Set I := {i | x i ≠ z i}

def Agree (E : Set I) (x z : Word A) : Prop := ∀ i ∈ E, x i = z i

structure Menus (H B : Type) where
  actions : H → Set B
  live : ∀ h, (actions h).Nonempty

def Compatible (M : Menus H B) (h k : H) : Prop :=
  ∃ a, a ∈ M.actions h ∧ a ∈ M.actions k

def Incompatible (M : Menus H B) (h k : H) : Prop := ¬ Compatible M h k

def Helly2 (M : Menus H B) : Prop :=
  ∀ S : Set H, S.Nonempty → (∀ h ∈ S, ∀ k ∈ S, h ≠ k → Compatible M h k) →
    ∃ a, ∀ h ∈ S, a ∈ M.actions h

def Rule (M : Menus H B) (P : H → Y → Prop) : Prop :=
  ∃ g : Y → Option B, ∀ h y, P h y → ∃ a ∈ M.actions h, g y = some a

def MenuGamma (w : Catalog H A) (M : Menus H B) : Set (Set I) :=
  {E | Rule M (fun h x => Agree E (w h) x)}

def MenuRobust (K : Channel A Y) (w : Catalog H A) (M : Menus H B) : Prop :=
  Rule M fun h y => y ∈ K.out (w h)

def Diffs (w : Catalog H A) (R : H → H → Prop) : Set (Set I) :=
  {S | ∃ h k, R h k ∧ diff (w h) (w k) = S}

def Minima (B : Set (Set I)) : Set (Set I) :=
  {S | S ∈ B ∧ ∀ T ∈ B, T ⊆ S → S ⊆ T}

structure Faults (P : Type) where
  sets : Set (Set P)
  live : sets.Nonempty

abbrev RecordAt (A : I → Type) (p : P → I) (E : Set P) := (j : E) → A (p j.val)

def errorChannel (A : I → Type) (p : P → I) (E : Set P) (J : Faults P) :
    Channel A (RecordAt A p E) where
  out x := {r | ∃ U ∈ J.sets, ∀ j : E, j.val ∉ U → r j = x (p j.val)}
  live x := by
    obtain ⟨U, hu⟩ := J.live
    exact ⟨fun j => x (p j.val), U, hu, fun _ _ => rfl⟩

def bounded [Fintype P] (P' : Set P) (t : ℕ) : Prop := P'.toFinset.card ≤ t

def independent (P : Type) [Fintype P] (t : ℕ) : Faults P where
  sets := {U | bounded U t}
  live := ⟨∅, by
    rw [Set.mem_ofPred_eq]
    unfold bounded
    rw [@Set.toFinset_empty, Finset.card_empty]
    exact Nat.zero_le t⟩
end Alemetria.P105

namespace Alemetria.P103
open Alemetria.P105
open scoped BigOperators Classical
variable {H B I Y : Type} {X Z : I → Type}

abbrev MinimalDifferences (M : Menus H B) (w : Catalog H X) : Set (Set I) :=
  Minima (Diffs w (Incompatible M))

abbrev Position (r : I → ℕ) := Σ i, Fin (r i)

def nameAt (r : I → ℕ) (p : Position r) : I := p.1

def allPositions (r : I → ℕ) : Set (Position r) := Set.univ

abbrev Received (X : I → Type) (r : I → ℕ) :=
  RecordAt X (nameAt r) (allPositions r)

def noisy [Fintype I] (X : I → Type) (r : I → ℕ) (t : ℕ) :
    Channel X (Received X r) :=
  errorChannel X (nameAt r) (allPositions r) (independent (Position r) t)

abbrev Stable [Fintype I] (M : Menus H B) (w : Catalog H X) (r : I → ℕ) (t : ℕ) : Prop :=
  MenuRobust (noisy X r t) w M

noncomputable def weight [Fintype I] (r : I → ℕ) (S : Set I) : ℕ :=
  ∑ i ∈ S.toFinset, r i

def restrictMenus (M : Menus H B) (S : Set H) : Menus S B :=
  ⟨fun h => M.actions h.val, fun h => M.live h.val⟩

def StablePlans [Fintype I] (M : Menus H B) (w : Catalog H X) (t : ℕ) : Set (I → ℕ) :=
  {r | Stable M w r t}

abbrev oneRepeat (_ : Fin 3) : ℕ := 1

/- The maps below use arbitrary decidable equality (classical only for arbitrary H).
Do not use finite enumeration of H, which may be any size >= 3. -/

theorem stable_iff_cover [Fintype I] (M : Menus H B) (w : Catalog H X) (hh : Helly2 M)
    (r : I → ℕ) (t : ℕ) :
    Stable M w r t ↔ ∀ S ∈ MinimalDifferences M w, 2 * t + 1 ≤ weight r S := by sorry

theorem nonhelly_counterexample [Finite H] {M : Menus H B} (h : ¬ Helly2 M) :
    ∃ (S : Set H), S.Nonempty ∧
      ∃ w v : Catalog S (fun _ : Fin 3 => Bool),
        MenuGamma w (restrictMenus M S) = MenuGamma v (restrictMenus M S) ∧
        Stable (restrictMenus M S) w oneRepeat 1 ∧ ¬ Stable (restrictMenus M S) v oneRepeat 1 := by sorry

theorem helly2_iff_transfer [Finite H] (M : Menus H B) :
    Helly2 M ↔ ∀ (S : Set H), S.Nonempty → ∀ (I : Type) [Fintype I]
      (X Z : I → Type) (w : Catalog S X) (v : Catalog S Z),
      MenuGamma w (restrictMenus M S) = MenuGamma v (restrictMenus M S) →
        ∀ t : ℕ, StablePlans (restrictMenus M S) w t = StablePlans (restrictMenus M S) v t := by sorry
end Alemetria.P103

namespace Alemetria.P105
variable {I : Type} {A : I → Type} {Y H D : Type}

def Gamma (w : Catalog H A) (F : H → D) : Set (Set I) :=
  {E | ∀ h k, Agree E (w h) (w k) → F h = F k}

def Robust (K : Channel A Y) (w : Catalog H A) (F : H → D) : Prop :=
  ∃ g : Y → Option D, ∀ h y, y ∈ K.out (w h) → g y = some (F h)

def Determined (K : Channel A Y) : Prop :=
  ∃ verdict : Set (Set I) → Prop, ∀ (H D : Type) [Finite H]
    (w : Catalog H A) (F : H → D), Robust K w F ↔ verdict (Gamma w F)

def labels (n : ℕ) (i : Fin n) : Bool := if i.val = 0 then false else true

def Witness (K : Channel A Y) (n : ℕ) : Prop :=
  ∃ w v : Catalog (Fin n) A, Gamma w (labels n) = Gamma v (labels n) ∧
    Robust K w (labels n) ∧ ¬ Robust K v (labels n)

def SmallTransfer (K : Channel A Y) : Prop :=
  ∀ {H H' D D' : Type} (_ : H ↪ Fin 2) (_ : H' ↪ Fin 2)
    (w : Catalog H A) (F : H → D) (v : Catalog H' A) (F' : H' → D'),
    Gamma w F = Gamma v F' → (Robust K w F ↔ Robust K v F')

abbrev BitAlphabet (_ : Bool) := Bool

abbrev Bits := Word BitAlphabet

def flip (x : Bits) : Bits := fun i => !(x i)

def commonFault : Channel BitAlphabet Bits where
  out x := {y | y = x ∨ y = flip x}
  live x := ⟨x, .inl rfl⟩

theorem p105_expanded [Finite I] [∀ i, Nontrivial (A i)] (K : Channel A Y) :
    (∃ verdict : Set (Set I) → Prop,
      ∀ (H D : Type) [Finite H] (w : H → ((i : I) → A i)) (F : H → D),
        (∃ g : Y → Option D, ∀ h y, y ∈ K.out (w h) → g y = some (F h)) ↔
        verdict {E | ∀ a b, (∀ i ∈ E, w a i = w b i) → F a = F b}) ↔
    (∃ L : Set (Set I),
      (∀ ⦃S T⦄, S ⊆ T → T ∈ L → S ∈ L) ∧
      ∀ x z, (∃ y, y ∈ K.out x ∧ y ∈ K.out z) ↔ {i | x i ≠ z i} ∈ L) := by sorry

theorem failure_iff_witness [Finite I] [∀ i, Nontrivial (A i)] (K : Channel A Y) :
    ¬ Determined K ↔ Witness K 2 ∨ Witness K 3 := by sorry

theorem sharp_three : SmallTransfer commonFault ∧ ¬ Witness commonFault 2 ∧
    Witness commonFault 3 ∧ ¬ Determined commonFault := by sorry
end Alemetria.P105
