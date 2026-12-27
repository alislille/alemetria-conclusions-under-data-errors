module
-- Алеметрия / Alemetria · 0.1
-- Автор исследования: A.V.Blinkova.
-- © 2026 A.V.Blinkova, оригинальные исследовательские материалы. Новая лицензия не предоставлена.
public import Alemetria.P105.Menus
public import Alemetria.P105.Bounded
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Alemetria.P103

open Alemetria.P105
open scoped BigOperators Classical

variable {H B I Y : Type} {X : I → Type}

/-- Alemetria P103/1, §17.1: every reachable observation has a common permissible action. -/
def FibresOK (M : Menus H B) (P : H → Y → Prop) : Prop :=
  ∀ y, (∃ h, P h y) → ∃ a, ∀ h, P h y → a ∈ M.actions h

/-- Alemetria P103/1, §17.1: partial rules and nonempty fibre intersections are equivalent. -/
theorem rule_iff_fibres (M : Menus H B) (P : H → Y → Prop) :
    Rule M P ↔ FibresOK M P := by
  classical
  constructor
  · rintro ⟨g, hg⟩ y ⟨h, hy⟩
    obtain ⟨a, _, hga⟩ := hg h y hy
    refine ⟨a, ?_⟩
    intro k hk
    obtain ⟨b, hb, hgb⟩ := hg k y hk
    exact (Option.some.inj (hga.symm.trans hgb)).symm ▸ hb
  · intro fib
    refine ⟨fun y => if p : ∃ h, P h y then some (fib y p).choose else none, ?_⟩
    intro h y hhy
    have p : ∃ h, P h y := ⟨h, hhy⟩
    exact ⟨_, (fib y p).choose_spec h hhy, dite_eq_left p⟩

abbrev Sufficient (M : Menus H B) (w : Catalog H X) (J : Set I) : Prop :=
  J ∈ MenuGamma w M

/-- Alemetria P103/1, §17.1, (17.1), quantified by attainable restrictions (one reference
history per nonempty fibre). Does not require a Helly assumption. -/
theorem sufficient_iff_truth_fibres (M : Menus H B) (w : Catalog H X) (J : Set I) :
    Sufficient M w J ↔ ∀ k, ∃ a, ∀ h, Agree J (w h) (w k) → a ∈ M.actions h := by
  change Rule M (fun h y => Agree J (w h) y) ↔ _
  rw [rule_iff_fibres]
  constructor
  · intro hf k
    exact hf (w k) ⟨k, fun _ _ => rfl⟩
  · rintro hf y ⟨k, hk⟩
    obtain ⟨a, ha⟩ := hf k
    exact ⟨a, fun h hh => ha h fun i hi => (hh i hi).trans (hk i hi).symm⟩

/-- Alemetria P103/1, §17.2, (17.2): inclusion-minimal supports, not smallest cardinality. -/
abbrev MinimalDifferences (M : Menus H B) (w : Catalog H X) : Set (Set I) :=
  Minima (Diffs w (Incompatible M))

/-- Alemetria P103/1, §17.2, (17.3): exact recovery from maximal insufficient packets. -/
theorem recover_from_sufficient (M : Menus H B) (w : Catalog H X) (hh : Helly2 M) :
    Recover (MenuGamma w M) = MinimalDifferences M w := by
  rw [menu_good w hh, recover_good]

/-- Alemetria P103/1, §17.2: inclusion-minimal conflict sets are the precise hitting constraints. -/
theorem sufficient_iff_hits [Finite I] (M : Menus H B) (w : Catalog H X)
    (hh : Helly2 M) (J : Set I) :
    Sufficient M w J ↔ ∀ S ∈ MinimalDifferences M w, (J ∩ S).Nonempty := by
  change J ∈ MenuGamma w M ↔ _
  rw [menu_good w hh]
  constructor
  · intro h S hS
    obtain ⟨u, v, hc, rfl⟩ := hS.1
    exact (disagree_iff _ _ _).mp (h u v hc)
  · intro h u v hc
    obtain ⟨S, hS, hsubset⟩ := below_minimum
      (B := Diffs w (Incompatible M)) (S := diff (w u) (w v)) ⟨u, v, hc, rfl⟩
    obtain ⟨i, hi, his⟩ := h S hS
    exact (disagree_iff _ _ _).mpr ⟨i, hi, hsubset his⟩

/-- Alemetria P103/2, §17.3: all physical positions of a planned nonnegative repeat vector. -/
abbrev Position (r : I → ℕ) := Σ i, Fin (r i)

def nameAt (r : I → ℕ) (p : Position r) : I := p.1

def allPositions (r : I → ℕ) : Set (Position r) := Set.univ

@[simp] theorem mem_allPositions (r : I → ℕ) (j : Position r) : j ∈ allPositions r := trivial

abbrev Received (X : I → Type) (r : I → ℕ) :=
  RecordAt X (nameAt r) (allPositions r)

def noisy [Fintype I] (X : I → Type) (r : I → ℕ) (t : ℕ) :
    Channel X (Received X r) :=
  errorChannel X (nameAt r) (allPositions r) (independent (Position r) t)

abbrev Stable [Fintype I] (M : Menus H B) (w : Catalog H X) (r : I → ℕ) (t : ℕ) : Prop :=
  MenuRobust (noisy X r t) w M

/-- Alemetria P103/2, §17.3: each named check has precisely its specified multiplicity. -/
theorem multiplicity_eq [Fintype I] (r : I → ℕ) (i : I) :
    multiplicity (nameAt r) (allPositions r) i = r i := by
  classical
  let e : {p : Position r // nameAt r p = i} ≃ Fin (r i) := {
    toFun p := cast (congrArg (fun j => Fin (r j)) p.2) p.1.2
    invFun k := ⟨⟨i, k⟩, rfl⟩
    left_inv := by
      rintro ⟨⟨j, k⟩, hj⟩
      change j = i at hj
      cases hj
      rfl
    right_inv := fun _ => rfl }
  calc
    multiplicity (nameAt r) (allPositions r) i = (Finset.univ.filter (fun p : Position r => nameAt r p = i)).card := by
      unfold multiplicity
      exact congrArg Finset.card (Finset.ext fun _ => by simp)
    _ = Fintype.card {p : Position r // nameAt r p = i} := (Fintype.card_subtype _).symm
    _ = r i := by simpa using Fintype.card_congr e

noncomputable def weight [Fintype I] (r : I → ℕ) (S : Set I) : ℕ :=
  ∑ i ∈ S.toFinset, r i

theorem weight_mono [Fintype I] (r : I → ℕ) {S T : Set I} (h : S ⊆ T) :
    weight r S ≤ weight r T := by
  classical
  exact Finset.sum_le_sum_of_subset (fun _ hi => Set.mem_toFinset.mpr (h (Set.mem_toFinset.mp hi)))

/-- Alemetria P103/2, §17.3: distance between repeated true records. -/
theorem repeated_distance [Fintype I] (r : I → ℕ) (u v : Word X) :
    (Finset.univ.filter (fun p : Position r => u (p.1) ≠ v (p.1))).card = weight r (diff u v) := by
  classical
  have hc := count_positions (nameAt r) (allPositions r) (diff u v)
  refine (Eq.trans ?_ hc).trans ?_
  · apply congrArg Finset.card
    ext p
    constructor
    · intro hp
      exact Set.mem_toFinset.mpr ⟨(Finset.mem_filter.mp hp).2, trivial⟩
    · intro hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Set.mem_toFinset.mp hp).1⟩
  · simp [weight, multiplicity_eq]

/-- Alemetria P103/2, §17.3: two distinct error patterns are allowed when comparing
possible records, and budget t counts individual positions. -/
theorem ball_overlap [Fintype I] (r : I → ℕ) (t : ℕ) (u v : Word X) :
    Conf (noisy X r t) u v ↔ weight r (diff u v) ≤ 2 * t := by
  have h := independent_conf (nameAt r) (allPositions r) t u v
  refine h.trans (Iff.of_eq (congrArg (fun n => n ≤ 2 * t) ?_))
  refine (Eq.trans ?_ (repeated_distance r u v))
  apply congrArg Finset.card
  ext p
  constructor
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Set.mem_toFinset.mp hp).1⟩
  · intro hp
    exact Set.mem_toFinset.mpr ⟨(Finset.mem_filter.mp hp).2, trivial⟩

/-- Alemetria P103/2, §17.3, (17.4): all plans, with multiplicity and natural error budget,
equivalently cover the pair-difference antichain with threshold 2*t+1. -/
theorem stable_iff_cover [Fintype I] (M : Menus H B) (w : Catalog H X) (hh : Helly2 M)
    (r : I → ℕ) (t : ℕ) :
    Stable M w r t ↔ ∀ S ∈ MinimalDifferences M w, 2 * t + 1 ≤ weight r S := by
  change Rule M (fun h y => y ∈ (noisy X r t).out (w h)) ↔ _
  rw [helly_rule hh]
  constructor
  · intro h S hS
    obtain ⟨u, v, hc, rfl⟩ := hS.1
    have hn := h u v hc
    change ¬ Conf (noisy X r t) (w u) (w v) at hn
    rw [ball_overlap] at hn
    omega
  · intro h u v hc hf
    have hh' : Conf (noisy X r t) (w u) (w v) := hf
    have hc' := (ball_overlap r t (w u) (w v)).mp hh'
    obtain ⟨S,hS,hsub⟩ := below_minimum (B := Diffs w (Incompatible M))
      (S := diff (w u) (w v)) ⟨u, v, hc, rfl⟩
    have hh'' := (h S hS).trans (weight_mono r hsub)
    omega

end Alemetria.P103

