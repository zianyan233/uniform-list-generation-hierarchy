import Closure

/-! A linear k-uniform incidence system with one marker block per edge. -/
namespace ListGen
open Finset

structure Design (V E : Type) (k : ℕ) where
  row : E → Fin k → V
  copies : E → ℕ
  inj : ∀ e, Function.Injective (row e)
  unique : ∀ e f a b c d, a ≠ b →
    row e a = row f c → row e b = row f d → e = f

abbrev Item (V E : Type) := (V × ℕ) ⊕ (E × ℕ)
namespace Design

variable {V E : Type} {k m j n : ℕ} (D : Design V E k)

def lang (v : V) : Set (Item V E) :=
  { x | match x with
    | .inl (w,_) => w = v
    | .inr (e,t) => t < D.copies e ∧ ∃ a, D.row e a = v }

theorem injective : Function.Injective D.lang := by
  intro v w h
  have p : Sum.inl (v,0) ∈ D.lang w := h ▸ (show Sum.inl (v,0) ∈ D.lang v from rfl)
  exact p

theorem infinite (v : V) : (D.lang v).Infinite := by
  let g : ℕ → Item V E := fun t => Sum.inl (v,t)
  have inj : Function.Injective g := by
    intro a b h
    exact congrArg Prod.snd (Sum.inl.inj h)
  apply (Set.infinite_range_of_injective inj).mono
  rintro x ⟨t,rfl⟩
  rfl

theorem private_fresh (X : Finset (Item V E)) (v : V) :
    ∃ t : ℕ, Sum.inl (v,t) ∉ X := by
  have inj : Function.Injective (fun t : ℕ => (Sum.inl (v,t) : Item V E)) := by
    intro a b h
    exact congrArg Prod.snd (Sum.inl.inj h)
  obtain ⟨_,⟨t,rfl⟩,miss⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finset X
  exact ⟨t,miss⟩

variable [DecidableEq V] [DecidableEq E]

def block (e : E) : Finset (Item V E) :=
  (range (D.copies e)).image (fun t => Sum.inr (e,t))

theorem block_card (e : E) : (D.block e).card = D.copies e := by
  unfold block
  rw [card_image_of_injective,card_range]
  intro a b h
  exact congrArg Prod.snd (Sum.inr.inj h)

theorem shared (e : E) (a : Fin k) (x : Item V E) (h : x ∈ D.block e) :
    x ∈ D.lang (D.row e a) := by
  obtain ⟨t,small,rfl⟩ := mem_image.mp h
  exact ⟨mem_range.mp small,a,rfl⟩

/-- Private points and ALL off-edge markers are disjoint for the k targets. -/
theorem pair (e : E) {a b : Fin k} (ab : a ≠ b) (x : Item V E)
    (ha : x ∈ D.lang (D.row e a)) (hb : x ∈ D.lang (D.row e b)) :
    x ∈ D.block e := by
  rcases x with ⟨v,t⟩ | ⟨f,t⟩
  · change v = D.row e a at ha
    change v = D.row e b at hb
    exact (ab (D.inj e (ha.symm.trans hb))).elim
  · obtain ⟨small,c,hc⟩ := ha
    obtain ⟨_,d,hd⟩ := hb
    have eq := D.unique e f a b c d ab hc.symm hd.symm
    subst f
    exact mem_image.mpr ⟨t,mem_range.mpr small,rfl⟩

theorem upper [Nonempty V] (p : 0 < k) : At D.lang Set.univ k 1 := by
  apply of_samples
  intro X size _consistent
  choose t fresh using private_fresh X
  obtain ⟨x,hx⟩ := card_pos.mp size
  rcases x with ⟨v,s⟩ | ⟨e,s⟩
  · refine ⟨fun _ => .inl (v,t v),?_⟩
    intro w wh
    exact ⟨⟨0,p⟩,wh.2 (.inl (v,s)) hx,fresh _⟩
  · refine ⟨fun r => .inl (D.row e r,t (D.row e r)),?_⟩
    intro w wh
    obtain ⟨_,r,hr⟩ := wh.2 _ hx
    exact ⟨r,hr,fresh _⟩

/-- Every successful tuple on one full block must contain at least k slots. -/
theorem lower (e : E) (hit : Hit D.lang (Set.range (D.row e)) (D.block e) j) :
    k ≤ j := by
  obtain ⟨g,h⟩ := hit
  choose seat ok fresh using fun a => h _ ⟨a,rfl⟩
  have inj : Function.Injective seat := by
    intro a b eq
    by_contra ab
    exact fresh a (D.pair e ab _ (ok a) (by rw [eq]; exact ok b))
  simpa using Fintype.card_le_of_injective seat inj

def Ramsey (m : ℕ) : Prop :=
  ∀ (c : V → Fin m) (n : ℕ), ∃ e : E, n ≤ D.copies e ∧
    ∃ r, ∀ a, c (D.row e a) = r

theorem separate (ram : D.Ramsey m) (small : j < k) : ¬ Cover D.lang m j := by
  intro cover
  obtain ⟨c,n,_,atN⟩ := uniform_coloring.mp cover
  obtain ⟨e,big,r,mono⟩ := ram c n
  have large : n ≤ (D.block e).card := by rwa [D.block_card]
  apply Nat.not_le_of_lt small
  apply D.lower e
  apply on_sample (atN r) large
  rintro v ⟨a,rfl⟩
  exact ⟨mono a,D.shared e a⟩

#print axioms injective
#print axioms infinite
#print axioms block_card
#print axioms shared
#print axioms pair
#print axioms upper
#print axioms lower
#print axioms separate
end Design
end ListGen
