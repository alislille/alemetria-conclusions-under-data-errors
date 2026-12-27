module
-- Алеметрия / Alemetria · 0.1
-- Автор исследования: A.V.Blinkova.
-- © 2026 A.V.Blinkova, оригинальные исследовательские материалы. Новая лицензия не предоставлена.
public import Alemetria.P103.Core
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Alemetria.P103

open Alemetria.P105
open scoped BigOperators Classical

variable {H H' B B' I : Type} {X Z : I → Type}

/-- Alemetria P103, §17.1, §17.4: restricting histories preserves their original menus. -/
def restrictMenus (M : Menus H B) (S : Set H) : Menus S B :=
  ⟨fun h => M.actions h.val, fun h => M.live h.val⟩

/-- Alemetria P103/3, Theorem 17.1: Helly2 is hereditary on nonempty subfamilies. -/
theorem helly2_restrict {M : Menus H B} (hm : Helly2 M) (S : Set H) :
    Helly2 (restrictMenus M S) := by
  intro T hn hp
  have fn : (Subtype.val '' T).Nonempty := hn.image _
  have fp : ∀ h ∈ Subtype.val '' T, ∀ k ∈ Subtype.val '' T,
      h ≠ k → Compatible M h k := by
    rintro _ ⟨h,hh,rfl⟩ _ ⟨k,hk,rfl⟩ hne
    exact hp h hh k hk (fun e => hne (congrArg Subtype.val e))
  obtain ⟨a,ha⟩ := hm _ fn fp
  exact ⟨a, fun h hh => ha h.val ⟨h,hh,rfl⟩⟩

/-- Alemetria P103/2, Theorem 17.1 forward implication: sufficient packages determine
all stable plans for 2-Helly menus. Universally quantified alphabet families need not coincide. -/
theorem stable_transfer [Fintype I] (M : Menus H B) (N : Menus H' B')
    (w : Catalog H X) (v : Catalog H' Z) (hm : Helly2 M) (hn : Helly2 N)
    (hg : MenuGamma w M = MenuGamma v N) (r : I → ℕ) (t : ℕ) :
    Stable M w r t ↔ Stable N v r t := by
  have he : MinimalDifferences M w = MinimalDifferences N v :=
    (recover_from_sufficient M w hm).symm.trans
      ((congrArg Recover hg).trans (recover_from_sufficient N v hn))
  rw [stable_iff_cover M w hm, stable_iff_cover N v hn, he]

/-- Alemetria, §17.1. The family of stable precommitted repeat-vectors. -/
def StablePlans [Fintype I] (M : Menus H B) (w : Catalog H X) (t : ℕ) : Set (I → ℕ) :=
  {r | Stable M w r t}

/-- Alemetria P103/3, §17.4: a minimal failure consists of a nonempty incompatible whole
with every nonempty proper subset jointly feasible. -/
def MinimalFailure (M : Menus H B) : Prop :=
  Nonempty H ∧ (∀ h k, h ≠ k → Compatible M h k) ∧
    ¬ (∃ a, ∀ h, a ∈ M.actions h) ∧
    ∀ T : Set H, T.Nonempty → T ≠ Set.univ → ∃ a, ∀ h ∈ T, a ∈ M.actions h

/-- Alemetria P103/3, §17.4: every finite non-Helly2 family has a minimal failure subdomain. -/
theorem exists_minimal_failure [Finite H] {M : Menus H B} (hn : ¬ Helly2 M) :
    ∃ S : Set H, S.Nonempty ∧ MinimalFailure (restrictMenus M S) := by
  classical
  let Bad : Set (Set H) := {S | S.Nonempty ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Compatible M a b) ∧
    ¬ (∃ z, ∀ h ∈ S, z ∈ M.actions h)}
  have hb : Bad.Nonempty := by
    by_contra h
    apply hn
    intro S hs hp
    by_contra hc
    exact h ⟨S, hs, hp, hc⟩
  obtain ⟨W,hW⟩ := hb
  obtain ⟨S,hmin,_⟩ := below_minimum (B := Bad) hW
  have hBad : S.Nonempty ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Compatible M a b) ∧
      ¬ (∃ z, ∀ h ∈ S, z ∈ M.actions h) := hmin.1
  have hnS : Nonempty S := by
    obtain ⟨h,hh⟩ := hBad.1
    exact ⟨⟨h,hh⟩⟩
  refine ⟨S, hBad.1, hnS, ?_, ?_, ?_⟩
  · exact fun h k hne => hBad.2.1 h.val h.property k.val k.property (fun he => hne (Subtype.ext he))
  · rintro ⟨a,ha⟩
    exact hBad.2.2 ⟨a, fun h hh => ha ⟨h,hh⟩⟩
  · intro T ht hp
    by_contra hc
    let U : Set H := Subtype.val '' T
    have hsub : U ⊆ S := by
      rintro _ ⟨h,_,rfl⟩
      exact h.property
    have nh : ¬ (∃ z, ∀ h ∈ U, z ∈ M.actions h) := by
      rintro ⟨z,hz⟩
      exact hc ⟨z, fun h hh => hz h.val ⟨h,hh,rfl⟩⟩
    have hx : U ∈ Bad :=
      ⟨ht.image _, fun a ha b hb hne => hBad.2.1 a (hsub ha) b (hsub hb) hne, nh⟩
    have he : S ⊆ U := hmin.2 U hx hsub
    apply hp
    apply Set.eq_univ_of_forall
    intro h
    obtain ⟨j,hj,heq⟩ := he h.property
    exact (Subtype.ext heq : j = h) ▸ hj


private theorem three_histories (M : Menus H B) (hf : MinimalFailure M) :
    ∃ a b c : H, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨a⟩ := hf.1
  have eb : ∃ b, b ≠ a := by
    by_contra h
    obtain ⟨z,hz⟩ := M.live a
    apply hf.2.2.1
    refine ⟨z, fun h' => ?_⟩
    have he : h' = a := by_contra fun hn => h ⟨h',hn⟩
    simpa [he] using hz
  obtain ⟨b,hba⟩ := eb
  have ec : ∃ c, c ≠ a ∧ c ≠ b := by
    by_contra hc
    have cover : ∀ h, h = a ∨ h = b := by
      intro h
      by_cases he : h = a
      · exact .inl he
      · exact .inr (by_contra fun hn => hc ⟨h,he,hn⟩)
    obtain ⟨z,hza,hzb⟩ := hf.2.1 a b hba.symm
    exact hf.2.2.1 ⟨z, fun h => (cover h).elim (fun e => e.symm ▸ hza) (fun e => e.symm ▸ hzb)⟩
  obtain ⟨c,hca,hcb⟩ := ec
  exact ⟨a,b,c,hba.symm,hca.symm,hcb.symm⟩

/-- Alemetria P103/3, §17.4: every nonempty package of nonconstant columns of a
minimal failure is sufficient, and the empty package is insufficient. -/
theorem nonconstant_columns_minimal_failure {M : Menus H B} (hf : MinimalFailure M)
    (w : Catalog H X) (hn : ∀ i, ∃ a b, w a i ≠ w b i) :
    MenuGamma w M = {J : Set I | J.Nonempty} := by
  apply Set.ext
  intro J
  change Sufficient M w J ↔ J.Nonempty
  rw [sufficient_iff_truth_fibres]
  constructor
  · intro h
    by_contra he
    obtain ⟨k⟩ := hf.1
    obtain ⟨a,ha⟩ := h k
    exact hf.2.2.1 ⟨a, fun j => ha j fun i hi => (he ⟨i,hi⟩).elim⟩
  · rintro ⟨i,hi⟩ k
    obtain ⟨a,b,hab⟩ := hn i
    let T := {h : H | Agree J (w h) (w k)}
    have hnT : T.Nonempty := ⟨k, fun _ _ => rfl⟩
    have hp : T ≠ Set.univ := by
      intro hu
      have ha : a ∈ T := hu.symm ▸ Set.mem_univ a
      have hb : b ∈ T := hu.symm ▸ Set.mem_univ b
      exact hab ((ha i hi).trans (hb i hi).symm)
    exact hf.2.2.2 T hnT hp

abbrev oneRepeat (_ : Fin 3) : ℕ := 1

/- The maps below use arbitrary decidable equality (classical only for arbitrary H).
Do not use finite enumeration of H, which may be any size >= 3. -/
noncomputable def twoWords (a : H) : Catalog H (fun _ : Fin 3 => Bool) :=
  fun h _ => decide (h = a)

noncomputable def threeLabel (a b : H) (h : H) : Fin 3 :=
  if h = a then 0 else if h = b then 1 else 2

noncomputable def oneHot (a b : H) : Catalog H (fun _ : Fin 3 => Bool) :=
  fun h i => decide (i = threeLabel a b h)

/-- Alemetria P103/3, §17.4: construction of general non-Helly witness via 000/111
and 100/010/001, one read of each position, budget one. -/
theorem binary_witness (M : Menus H B) (hf : MinimalFailure M) :
    ∃ w v : Catalog H (fun _ : Fin 3 => Bool),
      MenuGamma w M = MenuGamma v M ∧ Stable M w oneRepeat 1 ∧ ¬ Stable M v oneRepeat 1 := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc⟩ := three_histories M hf
  let w := twoWords a
  let v := oneHot a b
  have hwa : ∀ i, w a i = true := by intro i; simp [w,twoWords]
  have hwb : ∀ i, w b i = false := by intro i; simp [w,twoWords,hab.symm]
  have hla : threeLabel a b a = (0 : Fin 3) := by simp [threeLabel]
  have hlb : threeLabel a b b = (1 : Fin 3) := by simp [threeLabel,hab.symm]
  have hlc : threeLabel a b c = (2 : Fin 3) := by simp [threeLabel,hac.symm,hbc.symm]
  have hc0 : ∀ i, ∃ h k, w h i ≠ w k i := fun i => ⟨a,b, by rw [hwa,hwb]; simp⟩
  have hc1 : ∀ i, ∃ h k, v h i ≠ v k i := by
    intro i
    fin_cases i
    · refine ⟨a,b,?_⟩
      simp [v,oneHot,hla,hlb]
    · refine ⟨b,a,?_⟩
      simp [v,oneHot,hla,hlb]
    · refine ⟨c,a,?_⟩
      simp [v,oneHot,hla,hlc]
  have hs : MenuGamma w M = MenuGamma v M :=
    (nonconstant_columns_minimal_failure hf w hc0).trans
      (nonconstant_columns_minimal_failure hf v hc1).symm
  refine ⟨w,v,hs,?_,?_⟩
  · change Rule M (fun h y => y ∈ (noisy _ _ _).out (w h))
    rw [rule_iff_fibres]
    intro y hy
    let T := {h : H | y ∈ (noisy (fun _ : Fin 3 => Bool) oneRepeat 1).out (w h)}
    have ht : T.Nonempty := hy
    have hp : T ≠ Set.univ := by
      intro h
      have ja : a ∈ T := h.symm ▸ Set.mem_univ a
      have jb : b ∈ T := h.symm ▸ Set.mem_univ b
      have conflict : Conf (noisy _ oneRepeat 1) (w a) (w b) := ⟨y,ja,jb⟩
      have hb := (ball_overlap oneRepeat 1 (w a) (w b)).mp conflict
      have hd : diff (w a) (w b) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro i
        change w a i ≠ w b i
        rw [hwa,hwb]
        simp
      have all_weight (U : Set (Fin 3)) (hu : U = Set.univ) : weight oneRepeat U = 3 := by
        unfold weight
        calc
          _ = ∑ i : Fin 3, oneRepeat i := by
            apply Finset.sum_congr ?_ (fun _ _ => rfl)
            ext i
            exact ⟨fun _ => Finset.mem_univ _, fun _ => Set.mem_toFinset.mpr (hu.symm ▸ Set.mem_univ i)⟩
          _ = _ := by simp
      rw [hd, all_weight _ rfl] at hb
      omega
    exact hf.2.2.2 T ht hp
  · change ¬ Rule M (fun h y => y ∈ (noisy _ _ _).out (v h))
    rw [rule_iff_fibres]
    intro hm
    let y : Received (fun _ : Fin 3 => Bool) oneRepeat := fun _ => false
    have hreach : ∀ h, y ∈ (noisy _ oneRepeat 1).out (v h) := by
      intro h
      let p : Position oneRepeat := ⟨threeLabel a b h, (0 : Fin 1)⟩
      refine ⟨↑({p} : Finset (Position oneRepeat)), (bounded_coe _ _).mpr (by simp), ?_⟩
      intro j hj
      have hn : j.val.1 ≠ threeLabel a b h := by
        intro he
        have hjp : j.val = p := by
          obtain ⟨⟨i,k⟩, hj⟩ := j
          change i = threeLabel a b h at he
          subst i
          have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
          subst k
          rfl
        exact hj (Finset.mem_singleton.mpr hjp)
      show false = decide (j.val.1 = threeLabel a b h)
      simp [hn]
    obtain ⟨h⟩ := hf.1
    obtain ⟨act,hok⟩ := hm y ⟨h,hreach h⟩
    exact hf.2.2.1 ⟨act,fun k => hok k (hreach k)⟩

/-- Alemetria P103/3, §17.4: non-Helly2 forces a transfer failure on a nonempty subdomain. -/
theorem nonhelly_counterexample [Finite H] {M : Menus H B} (h : ¬ Helly2 M) :
    ∃ (S : Set H), S.Nonempty ∧
      ∃ w v : Catalog S (fun _ : Fin 3 => Bool),
        MenuGamma w (restrictMenus M S) = MenuGamma v (restrictMenus M S) ∧
        Stable (restrictMenus M S) w oneRepeat 1 ∧ ¬ Stable (restrictMenus M S) v oneRepeat 1 := by
  obtain ⟨S,hs,hf⟩ := exists_minimal_failure h
  exact ⟨S,hs,binary_witness _ hf⟩

/-- Alemetria P103/1–3, Theorem 17.1: equivalence with universal equality of stable
plan families, over every nonempty subdomain, finite name type, alphabet(s), and t ≥ 0. -/
theorem helly2_iff_transfer [Finite H] (M : Menus H B) :
    Helly2 M ↔ ∀ (S : Set H), S.Nonempty → ∀ (I : Type) [Fintype I]
      (X Z : I → Type) (w : Catalog S X) (v : Catalog S Z),
      MenuGamma w (restrictMenus M S) = MenuGamma v (restrictMenus M S) →
        ∀ t : ℕ, StablePlans (restrictMenus M S) w t = StablePlans (restrictMenus M S) v t := by
  constructor
  · intro hh S _ I _ X Z w v hg t
    apply Set.ext
    intro r
    exact stable_transfer _ _ w v (helly2_restrict hh S) (helly2_restrict hh S) hg r t
  · intro h
    by_contra hf
    obtain ⟨S,hs,w,v,hg,hw,hv⟩ := nonhelly_counterexample hf
    have he := h S hs (Fin 3) (fun _ => Bool) (fun _ => Bool) w v hg 1
    have hr : oneRepeat ∈ StablePlans (restrictMenus M S) w 1 := hw
    rw [he] at hr
    exact hv hr

end Alemetria.P103
