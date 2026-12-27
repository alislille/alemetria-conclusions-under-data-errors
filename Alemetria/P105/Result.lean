module
public import Alemetria.P105.Sharp
public import Alemetria.P105.Menus
public import Alemetria.P105.Bounded

@[expose] public section

/-! P105/7, and a single theorem collecting the assertions in record P105. -/
namespace Alemetria.P105
variable {I : Type} {A : I → Type} {Y : Type}

/-- Diagonal edges act as private symbols; off-diagonal edges are shared.
An ordered pair is a symbol. Both orientations may be present. -/
def graphChannel (R : Word A → Word A → Prop) (hr : ∀ x, R x x) :
    Channel A (Word A × Word A) where
  out x := {e | R e.1 e.2 ∧ (x = e.1 ∨ x = e.2)}
  live x := ⟨(x, x), hr x, .inl rfl⟩

theorem graph_representation (R : Word A → Word A → Prop) (hr : ∀ x, R x x)
    (hs : ∀ x z, R x z → R z x) (x z : Word A) :
    Conf (graphChannel R hr) x z ↔ R x z := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h, hx⟩, _, hz⟩
    change x = a ∨ x = b at hx
    change z = a ∨ z = b at hz
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
    · exact hr _
    · exact h
    · exact hs _ _ h
    · exact hr _
  · exact fun h => ⟨(x, z), ⟨h, .inl rfl⟩, h, .inr rfl⟩

/-- A concrete parity decoder for the positive half of P105/5. -/
def parity (y : Bits) : Bool := xor (y false) (y true)

theorem parity_correct :
    ∀ i y, y ∈ commonFault.out (triple bit00 bit10 bit10 i) → parity y = labels 3 i := by
  intro i y hy
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
    (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i) with rfl | rfl | rfl <;>
      rcases hy with rfl | rfl <;> rfl

def HellyDetermined (K : Channel A Y) : Prop :=
  ∃ verdict : Set (Set I) → Prop, ∀ (H B : Type) [Finite H]
    (w : Catalog H A) (M : Menus H B), Helly2 M →
      (MenuRobust K w M ↔ verdict (MenuGamma w M))

theorem menu_sufficiency [Finite I] {K : Channel A Y} (hc : Criterion K) :
    HellyDetermined K := by
  obtain ⟨L, low, rep⟩ := hc
  exact ⟨fun G => Recover G ∩ L = ∅, fun _ _ _ w _ hm => menu_iff low rep w hm⟩

/-- Original registry record P105, column D: the iff, transfer for 2-Helly
menus, a two- or three-history obstruction, and sharpness of three. -/
theorem p105_full [Finite I] [∀ i, Nontrivial (A i)] (K : Channel A Y) :
    (Determined K ↔ Criterion K) ∧
    (Criterion K → HellyDetermined K) ∧
    (¬ Determined K ↔ Witness K 2 ∨ Witness K 3) ∧
    (SmallTransfer commonFault ∧ ¬ Witness commonFault 2 ∧
      Witness commonFault 3 ∧ ¬ Determined commonFault) :=
  ⟨p105 K, menu_sufficiency, failure_iff_witness K, sharp_three⟩

/-- Expanded left and right of the principal equivalence; no hidden catalog
filter or premise concerning the channel other than its nonempty output sets. -/
theorem p105_expanded [Finite I] [∀ i, Nontrivial (A i)] (K : Channel A Y) :
    (∃ verdict : Set (Set I) → Prop,
      ∀ (H D : Type) [Finite H] (w : H → ((i : I) → A i)) (F : H → D),
        (∃ g : Y → Option D, ∀ h y, y ∈ K.out (w h) → g y = some (F h)) ↔
        verdict {E | ∀ a b, (∀ i ∈ E, w a i = w b i) → F a = F b}) ↔
    (∃ L : Set (Set I),
      (∀ ⦃S T⦄, S ⊆ T → T ∈ L → S ∈ L) ∧
      ∀ x z, (∃ y, y ∈ K.out x ∧ y ∈ K.out z) ↔ {i | x i ≠ z i} ∈ L) :=
  p105 K
end Alemetria.P105
