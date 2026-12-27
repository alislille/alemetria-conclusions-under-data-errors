module
-- Алеметрия / Alemetria · интеграция 0.1
-- Автор исследования: A.V.Blinkova.
-- © 2026 A.V.Blinkova — оригинальные исследовательские материалы.
-- Исходные извещения сохраняются; новой лицензии не предоставлено.
-- См. evidence/Vendor_sources.tsv, исходный пакет и покрытие для ID деклараций.
public import Alemetria.P105.Support

@[expose] public section

/-! P105/2. A common action at every nonempty output fiber. The Helly
hypothesis concerns a family of menus, not the channel. -/
namespace Alemetria.P105
variable {I : Type} {A : I → Type} {Y H B : Type}

structure Menus (H B : Type) where
  actions : H → Set B
  live : ∀ h, (actions h).Nonempty

def Compatible (M : Menus H B) (h k : H) : Prop :=
  ∃ a, a ∈ M.actions h ∧ a ∈ M.actions k

def Incompatible (M : Menus H B) (h k : H) : Prop := ¬ Compatible M h k

/-- For finite H all subfamilies are finite. The empty fiber needs no action. -/
def Helly2 (M : Menus H B) : Prop :=
  ∀ S : Set H, S.Nonempty → (∀ h ∈ S, ∀ k ∈ S, h ≠ k → Compatible M h k) →
    ∃ a, ∀ h ∈ S, a ∈ M.actions h

/-- A single partial action rule, necessarily defined on every reachable output. -/
def Rule (M : Menus H B) (P : H → Y → Prop) : Prop :=
  ∃ g : Y → Option B, ∀ h y, P h y → ∃ a ∈ M.actions h, g y = some a

def MenuGamma (w : Catalog H A) (M : Menus H B) : Set (Set I) :=
  {E | Rule M (fun h x => Agree E (w h) x)}

def MenuRobust (K : Channel A Y) (w : Catalog H A) (M : Menus H B) : Prop :=
  Rule M fun h y => y ∈ K.out (w h)

theorem helly_rule {M : Menus H B} (hh : Helly2 M) (P : H → Y → Prop) :
    Rule M P ↔ ∀ h k, Incompatible M h k → ¬ ∃ y, P h y ∧ P k y := by
  classical
  constructor
  · rintro ⟨g, hg⟩ h k hn ⟨y, hy, hy'⟩
    obtain ⟨a, ha, hga⟩ := hg h y hy
    obtain ⟨b, hb, hgb⟩ := hg k y hy'
    have he : a = b := Option.some.inj (hga.symm.trans hgb)
    exact hn ⟨a, ha, he.symm ▸ hb⟩
  · intro hp
    let Fiber := fun y => {h | P h y}
    have act : ∀ y, (Fiber y).Nonempty → ∃ a, ∀ h ∈ Fiber y, a ∈ M.actions h := by
      intro y hne
      apply hh _ hne
      intro h h' k k' _
      by_contra hn
      exact hp h k hn ⟨y, h', k'⟩
    refine ⟨fun y => if p : (Fiber y).Nonempty then some (act y p).choose else none, ?_⟩
    intro h y hy
    have p : (Fiber y).Nonempty := ⟨h, hy⟩
    exact ⟨_, (act y p).choose_spec h hy, dite_eq_left p⟩

theorem menu_good (w : Catalog H A) {M : Menus H B} (hh : Helly2 M) :
    MenuGamma w M = Good w (Incompatible M) := by
  apply Set.ext
  intro E
  change Rule M (fun h x => Agree E (w h) x) ↔ _
  rw [helly_rule hh]
  constructor
  · exact fun hp h k hc ha => hp h k hc ⟨w k, ha, fun _ _ => rfl⟩
  · rintro hp h k hc ⟨x, ha, hb⟩
    exact hp h k hc (fun i hi => (ha i hi).trans (hb i hi).symm)

theorem menu_iff [Finite I] {K : Channel A Y} {L : Set (Set I)}
    (low : Lower L) (rep : Represents K L) (w : Catalog H A)
    {M : Menus H B} (hh : Helly2 M) :
    MenuRobust K w M ↔ Recover (MenuGamma w M) ∩ L = ∅ := by
  rw [menu_good w hh, recover_good, ← separated_iff_min low rep]
  exact helly_rule hh (fun h y => y ∈ K.out (w h))

theorem menu_transfer [Finite I] {K : Channel A Y} (hc : Criterion K)
    {H' B' : Type} [Finite H] [Finite H']
    (w : Catalog H A) (v : Catalog H' A) {M : Menus H B} {N : Menus H' B'}
    (hm : Helly2 M) (hn : Helly2 N) (he : MenuGamma w M = MenuGamma v N) :
    MenuRobust K w M ↔ MenuRobust K v N := by
  obtain ⟨_, low, rep⟩ := hc
  rw [menu_iff low rep w hm, menu_iff low rep v hn, he]
end Alemetria.P105
