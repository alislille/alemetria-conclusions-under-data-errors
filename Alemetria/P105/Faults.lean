module
-- Алеметрия / Alemetria · интеграция 0.1
-- Автор исследования: A.V.Blinkova.
-- © 2026 A.V.Blinkova — оригинальные исследовательские материалы.
-- Исходные извещения сохраняются; новой лицензии не предоставлено.
-- См. evidence/Vendor_sources.tsv, исходный пакет и покрытие для ID деклараций.
public import Alemetria.P105.Support

@[expose] public section

/-! P105/6. One family of possible fault locations for every history.
Positions P are distinct from names I. Only selected positions are recorded. -/
namespace Alemetria.P105
variable {I P : Type} {A : I → Type} {Y Z H D : Type}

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

def faultSupports (p : P → I) (E : Set P) (J : Faults P) : Set (Set I) :=
  {S | ∃ U ∈ J.sets, ∃ V ∈ J.sets, (p ⁻¹' S) ∩ E ⊆ U ∪ V}

theorem error_conf (p : P → I) (E : Set P) (J : Faults P) (x z : Word A) :
    Conf (errorChannel A p E J) x z ↔
      ∃ U ∈ J.sets, ∃ V ∈ J.sets, (p ⁻¹' diff x z) ∩ E ⊆ U ∪ V := by
  classical
  constructor
  · rintro ⟨r, ⟨U, hu, hx⟩, ⟨V, hv, hz⟩⟩
    refine ⟨U, hu, V, hv, ?_⟩
    rintro j ⟨hd, he⟩
    by_cases hj : j ∈ U
    · exact .inl hj
    right
    by_contra h'
    exact hd ((hx ⟨j, he⟩ hj).symm.trans (hz ⟨j, he⟩ h'))
  · rintro ⟨U, hu, V, hv, hs⟩
    let r : RecordAt A p E := fun j => if j.val ∈ U then z (p j.val) else x (p j.val)
    refine ⟨r, ⟨U, hu, fun _ h => ite_eq_right h⟩, ⟨V, hv, ?_⟩⟩
    intro j hj
    by_cases h : j.val ∈ U
    · exact ite_eq_left h
    change (if j.val ∈ U then _ else _) = _
    rw [ite_eq_right h]
    by_contra hd
    exact (hs (a := j.val) ⟨hd, j.property⟩).elim h hj

theorem error_criterion (A : I → Type) (p : P → I) (E : Set P) (J : Faults P) :
    Criterion (errorChannel A p E J) := by
  refine ⟨faultSupports p E J, ?_, error_conf p E J⟩
  rintro S T hs ⟨U, hu, V, hv, ht⟩
  exact ⟨U, hu, V, hv, fun _ hj => ht ⟨hs hj.1, hj.2⟩⟩

theorem covered_iff (p : P → I) (E U V : Set P) (x z : Word A) :
    (p ⁻¹' diff x z) ∩ E ⊆ U ∪ V ↔ Agree (p '' (E \ (U ∪ V))) x z := by
  constructor
  · rintro h _ ⟨j, ⟨he, hn⟩, rfl⟩
    by_contra hd
    exact hn (h ⟨hd, he⟩)
  · rintro h j ⟨hd, he⟩
    by_contra hn
    exact hd (h _ ⟨j, ⟨he, hn⟩, rfl⟩)

theorem error_verdict (p : P → I) (E : Set P) (J : Faults P)
    (w : Catalog H A) (F : H → D) :
    Robust (errorChannel A p E J) w F ↔
      ∀ U ∈ J.sets, ∀ V ∈ J.sets, p '' (E \ (U ∪ V)) ∈ Gamma w F := by
  rw [robust_iff]
  constructor
  · intro h U hu V hv a b ha
    by_contra hn
    exact h a b hn ((error_conf p E J _ _).mpr
      ⟨U, hu, V, hv, (covered_iff p E U V _ _).mpr ha⟩)
  · intro h a b hc hm
    obtain ⟨U, hu, V, hv, hs⟩ := (error_conf p E J _ _).mp hm
    exact hc (h U hu V hv a b ((covered_iff p E U V _ _).mp hs))

theorem no_repeat_conf (E : Set I) (J : Faults I) (x z : Word A) :
    Conf (errorChannel A id E J) x z ↔
      ∃ U ∈ J.sets, ∃ V ∈ J.sets, diff x z ∩ E ⊆ U ∪ V :=
  error_conf id E J x z

theorem no_repeat_verdict (E : Set I) (J : Faults I) (w : Catalog H A) (F : H → D) :
    Robust (errorChannel A id E J) w F ↔
      ∀ U ∈ J.sets, ∀ V ∈ J.sets, E \ (U ∪ V) ∈ Gamma w F := by
  rw [error_verdict]
  simp only [Set.image_id]

/-- Whole-source faults: every copy of a faulty name is vulnerable. -/
def sourceFaults (p : P → I) (J : Faults I) : Faults P where
  sets := (fun U => p ⁻¹' U) '' J.sets
  live := by
    obtain ⟨U, hu⟩ := J.live
    exact ⟨_, U, hu, rfl⟩

theorem source_conf (p : P → I) (E : Set P) (J : Faults I) (x z : Word A) :
    Conf (errorChannel A p E (sourceFaults p J)) x z ↔
    Conf (errorChannel A id (p '' E) J) x z := by
  rw [error_conf, no_repeat_conf]
  constructor
  · rintro ⟨_, ⟨U, hu, rfl⟩, _, ⟨V, hv, rfl⟩, hs⟩
    refine ⟨U, hu, V, hv, ?_⟩
    rintro _ ⟨hd, j, he, rfl⟩
    exact hs (a := j) ⟨hd, he⟩
  · rintro ⟨U, hu, V, hv, hs⟩
    exact ⟨_, ⟨U, hu, rfl⟩, _, ⟨V, hv, rfl⟩,
      fun j hj => hs ⟨hj.1, j, hj.2, rfl⟩⟩

theorem source_verdict (p : P → I) (E : Set P) (J : Faults I)
    (w : Catalog H A) (F : H → D) :
    Robust (errorChannel A p E (sourceFaults p J)) w F ↔
    Robust (errorChannel A id (p '' E) J) w F := by
  rw [robust_iff, robust_iff]
  simp only [Separated, source_conf]

/-- Repeating the *same* observation by lossless copying is a separate model. -/
def post (K : Channel A Y) (f : Y → Z) : Channel A Z where
  out x := f '' K.out x
  live x := by
    obtain ⟨y, hy⟩ := K.live x
    exact ⟨f y, y, hy, rfl⟩

theorem post_conf (K : Channel A Y) {f : Y → Z} (hf : Function.Injective f)
    (x z : Word A) : Conf (post K f) x z ↔ Conf K x z := by
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, ⟨v, hv, he⟩⟩
    exact ⟨u, hu, hf he ▸ hv⟩
  · rintro ⟨y, hx, hz⟩
    exact ⟨f y, ⟨y, hx, rfl⟩, ⟨y, hz, rfl⟩⟩

theorem copy_verdict (K : Channel A Y) {C : Type} [Nonempty C]
    (w : Catalog H A) (F : H → D) :
    Robust (post K (fun y (_ : C) => y)) w F ↔ Robust K w F := by
  have hi : Function.Injective (fun (y : Y) (_ : C) => y) := by
    intro y z h
    exact congrFun h (Classical.arbitrary C)
  rw [robust_iff, robust_iff]
  simp only [Separated, post_conf K hi]
end Alemetria.P105
