import Uniform
import Mathlib.Data.Fintype.Prod

/-! Closure dimension, exact color characterization, and pooling. -/
namespace ListGen
open Finset
variable {I U : Type} [DecidableEq U]
variable {F : I → Set U} {A J : Set I} {X : Finset U} {m k d : ℕ}

omit [DecidableEq U] in
theorem Core.all (sub : J ⊆ A) (core : Core F J X) :
    J ⊆ Fits F A X ∧ Core F (Fits F A X) X := by
  have t : J ⊆ Fits F A X := fun i hi => ⟨sub hi,fun u hu => (core u).mp hu i hi⟩
  exact ⟨t,fun u => ⟨fun h _ hi => hi.2 u h,fun a => (core u).mpr (fun i hi => a i (t hi))⟩⟩

/-- One output: rule out the finite closures of large realizable samples. -/
theorem one [Nonempty U] : At F A 1 d ↔
    ∀ S X : Finset U, (Fits F A S).Nonempty → Core F (Fits F A S) X → S.card < d := by
  rw [dimension (by decide)]
  constructor
  · intro h S X ne core
    have sub : S ⊆ X := fun u hu => (core u).mpr (fun _ hi => hi.2 u hu)
    exact lt_of_le_of_lt (card_le_card sub)
      (h X ⟨_,fun _ hi => hi.1,ne,core,singleton ne core⟩)
  · rintro h X ⟨J,sub,ne,core,_⟩
    exact h X X (ne.mono (Core.all sub core).1) (Core.all sub core).2

/-- Covers need not be disjoint. -/
def Cover (F : I → Set U) (m k : ℕ) : Prop :=
  ∃ A : Fin m → Set I, (∀ i, ∃ r, i ∈ A r) ∧ ∀ r, Uniform F (A r) k

theorem uniform_coloring : Cover F m k ↔
    ∃ (c : I → Fin m) (d : ℕ), 0 < d ∧ ∀ r, At F {i | c i = r} k d := by
  constructor
  · rintro ⟨A,covers,generate⟩
    choose c hc using covers
    choose d hd hg using generate
    refine ⟨c, univ.sup d + 1,Nat.succ_pos _,?_⟩
    intro r
    obtain ⟨G,works⟩ := hg r
    refine ⟨G,?_⟩
    intro h size i hi ok
    change c i = r at hi
    have step : d r ≤ univ.sup d := le_sup (mem_univ r)
    exact works h (by omega) i (by rw [← hi]; exact hc i) ok
  · rintro ⟨c,d,p,g⟩
    exact ⟨fun r => {i | c i = r},fun i => ⟨c i,rfl⟩,fun r => ⟨d,p,g r⟩⟩

theorem no_mono [Nonempty U] (p : 0 < k) :
    Cover F m k ↔ ∃ (c : I → Fin m) (d : ℕ), 0 < d ∧
      ∀ r X, Obstruction F {i | c i = r} k X → X.card < d := by
  simp_rw [uniform_coloring, dimension p]

theorem combine (c : Cover F m k) : Uniform F Set.univ (m*k) := by
  obtain ⟨color,b,p,t⟩ := uniform_coloring.mp c
  choose G ok using t
  let e : (Fin m × Fin k) ≃ Fin (m*k) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨b,p,fun h r => G (e.symm r).1 h (e.symm r).2,?_⟩
  intro h size i _ agree
  obtain ⟨j,hj⟩ := ok (color i) h size i rfl agree
  exact ⟨e (color i,j),by simpa using hj⟩

theorem pool (c : Cover F m 1) : Uniform F Set.univ m := by
  simpa using combine c

#print axioms one
#print axioms uniform_coloring
#print axioms no_mono
#print axioms combine
#print axioms pool
end ListGen
