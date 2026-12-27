module
-- Алеметрия / Alemetria · интеграция 0.1
-- Автор исследования: A.V.Blinkova.
-- © 2026 A.V.Blinkova — оригинальные исследовательские материалы.
-- Исходные извещения сохраняются; новой лицензии не предоставлено.
-- См. evidence/Vendor_sources.tsv, исходный пакет и покрытие для ID деклараций.
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! P105. Full dependent product. Names, diagnoses and observations are separate.
A channel is a relation with a nonempty output set at every input. -/
namespace Alemetria.P105
variable {I : Type} {A : I → Type} {Y H D : Type}

abbrev Word {I : Type} (A : I → Type) := (i : I) → A i
abbrev Catalog (H : Type) {I : Type} (A : I → Type) := H → Word A

structure Channel {I : Type} (A : I → Type) (Y : Type) where
  out : Word A → Set Y
  live : ∀ x, (out x).Nonempty

def Conf (K : Channel A Y) (x z : Word A) : Prop :=
  ∃ y, y ∈ K.out x ∧ y ∈ K.out z

def diff (x z : Word A) : Set I := {i | x i ≠ z i}

def Agree (E : Set I) (x z : Word A) : Prop := ∀ i ∈ E, x i = z i

/-- The entire noiseless family. No use of K or minimal differences. -/
def Gamma (w : Catalog H A) (F : H → D) : Set (Set I) :=
  {E | ∀ h k, Agree E (w h) (w k) → F h = F k}

/-- Decoder returns some diagnosis on every reachable observation.
None is permitted only on unreachable outputs, including an empty catalog. -/
def Robust (K : Channel A Y) (w : Catalog H A) (F : H → D) : Prop :=
  ∃ g : Y → Option D, ∀ h y, y ∈ K.out (w h) → g y = some (F h)

/-- A single verdict function for every finite named catalog and every target.
This formulation works even for different sizes and different diagnosis types. -/
def Determined (K : Channel A Y) : Prop :=
  ∃ verdict : Set (Set I) → Prop, ∀ (H D : Type) [Finite H]
    (w : Catalog H A) (F : H → D), Robust K w F ↔ verdict (Gamma w F)

def Transfer (K : Channel A Y) : Prop :=
  ∀ {H H' D D' : Type} [Finite H] [Finite H']
    (w : Catalog H A) (F : H → D) (v : Catalog H' A) (F' : H' → D'),
    Gamma w F = Gamma v F' → (Robust K w F ↔ Robust K v F')

def FixedTransfer (K : Channel A Y) : Prop :=
  ∀ {H D : Type} [Finite H] (w v : Catalog H A) (F : H → D),
    Gamma w F = Gamma v F → (Robust K w F ↔ Robust K v F)

def Lower (L : Set (Set I)) : Prop := ∀ ⦃S T⦄, S ⊆ T → T ∈ L → S ∈ L

def Represents (K : Channel A Y) (L : Set (Set I)) : Prop :=
  ∀ x z, Conf K x z ↔ diff x z ∈ L

def Criterion (K : Channel A Y) : Prop :=
  ∃ L : Set (Set I), Lower L ∧ Represents K L

def Homogeneous (K : Channel A Y) : Prop :=
  ∀ x z u v, diff x z = diff u v → (Conf K x z ↔ Conf K u v)

/-- The same conflict calculus applies to incompatible menus. -/
def Good (w : Catalog H A) (R : H → H → Prop) : Set (Set I) :=
  {E | ∀ h k, R h k → ¬ Agree E (w h) (w k)}

def Separated (K : Channel A Y) (w : Catalog H A) (R : H → H → Prop) : Prop :=
  ∀ h k, R h k → ¬ Conf K (w h) (w k)

def Clash (F : H → D) (h k : H) : Prop := F h ≠ F k

theorem conf_refl (K : Channel A Y) (x : Word A) : Conf K x x := by
  obtain ⟨y, hy⟩ := K.live x
  exact ⟨y, hy, hy⟩

theorem conf_symm {K : Channel A Y} {x z : Word A} (h : Conf K x z) : Conf K z x := by
  obtain ⟨y, hx, hz⟩ := h
  exact ⟨y, hz, hx⟩

theorem diff_self (x : Word A) : diff x x = ∅ := by
  exact Set.ext fun i => iff_of_false (fun h => h rfl) id

theorem diff_empty_iff (x z : Word A) : diff x z = ∅ ↔ x = z := by
  constructor
  · intro h
    funext i
    by_contra hn
    have hi : i ∈ diff x z := hn
    rw [h] at hi
    exact hi
  · rintro rfl
    exact diff_self x

theorem gamma_good (w : Catalog H A) (F : H → D) : Gamma w F = Good w (Clash F) := by
  apply Set.ext
  intro E
  constructor
  · exact fun he h k hc ha => hc (he h k ha)
  · intro he h k ha
    by_contra hc
    exact he h k hc ha

theorem robust_iff (K : Channel A Y) (w : Catalog H A) (F : H → D) :
    Robust K w F ↔ Separated K w (Clash F) := by
  classical
  constructor
  · rintro ⟨g, hg⟩ h k hc ⟨y, hy, h'y⟩
    exact hc (Option.some.inj ((hg h y hy).symm.trans (hg k y h'y)))
  · intro hs
    let Reach := fun y => ∃ h, y ∈ K.out (w h)
    refine ⟨fun y => if p : Reach y then some (F p.choose) else none, ?_⟩
    intro h y hy
    have p : Reach y := ⟨h, hy⟩
    simp only [dite_eq_left p]
    apply congrArg some
    by_contra hc
    exact hs p.choose h hc ⟨y, p.choose_spec, hy⟩

theorem determined_transfer {K : Channel A Y} (h : Determined K) : Transfer K := by
  obtain ⟨f, hf⟩ := h
  intro H H' D D' _ _ w F v F' e
  rw [hf H D w F, hf H' D' v F', e]

theorem transfer_fixed {K : Channel A Y} (h : Transfer K) : FixedTransfer K := by
  intro H D _ w v F e
  exact h w F v F e
end Alemetria.P105
