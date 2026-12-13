import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Set.Finite.Basic

/-! Finite histories, without any restrictions on the order or repetitions. -/
namespace ListGen
open Finset

variable {I U : Type} [DecidableEq U]

/-- A learner outputs a tuple simultaneously. Only one entry has to work.
The sample size counts distinct teacher examples, not elapsed time. -/
def At (F : I → Set U) (A : Set I) (k d : ℕ) : Prop :=
  ∃ G : List U → Fin k → U, ∀ h : List U, d ≤ h.toFinset.card →
    ∀ i ∈ A, (∀ u ∈ h, u ∈ F i) →
    ∃ r, G h r ∈ F i ∧ G h r ∉ h

def Uniform (F : I → Set U) (A : Set I) (k : ℕ) : Prop :=
  ∃ d, 0 < d ∧ At F A k d

def Fits (F : I → Set U) (A : Set I) (X : Finset U) : Set I :=
  {i | i ∈ A ∧ ∀ u ∈ X, u ∈ F i}

/-- At most k points hit all the languages outside X.
Unused tuple entries do not affect hitting. -/
def Hit (F : I → Set U) (J : Set I) (X : Finset U) (k : ℕ) : Prop :=
  ∃ g : Fin k → U, ∀ i ∈ J, ∃ r, g r ∈ F i ∧ g r ∉ X

def Core (F : I → Set U) (J : Set I) (X : Finset U) : Prop :=
  ∀ u, u ∈ X ↔ ∀ i ∈ J, u ∈ F i

/-- A core supporting a residual family of transversal number greater than k.
J may be infinite. -/
def Obstruction (F : I → Set U) (A : Set I) (k : ℕ) (X : Finset U) : Prop :=
  ∃ J : Set I, J ⊆ A ∧ J.Nonempty ∧ Core F J X ∧ ¬ Hit F J X k

variable {F : I → Set U} {A J : Set I} {X : Finset U} {k d : ℕ}

theorem on_sample (h : At F A k d) (large : d ≤ X.card) (sub : J ⊆ Fits F A X) :
    Hit F J X k := by
  obtain ⟨G, ok⟩ := h
  refine ⟨G X.toList, ?_⟩
  intro i hi
  obtain ⟨ia, agree⟩ := sub hi
  simpa using ok X.toList (by simpa using large) i ia (by simpa using agree)

theorem of_samples [Nonempty U] (h : ∀ X : Finset U, d ≤ X.card →
    (Fits F A X).Nonempty → Hit F (Fits F A X) X k) : At F A k d := by
  classical
  have all (X : Finset U) : ∃ g : Fin k → U, d ≤ X.card →
      ∀ i ∈ Fits F A X, ∃ r, g r ∈ F i ∧ g r ∉ X := by
    by_cases hx : d ≤ X.card ∧ (Fits F A X).Nonempty
    · obtain ⟨g,hg⟩ := h X hx.1 hx.2
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => Classical.arbitrary _, fun l i hi => (hx ⟨l,i,hi⟩).elim⟩
  choose g ok using all
  refine ⟨fun h => g h.toFinset, ?_⟩
  intro t large i hi agree
  simpa using ok t.toFinset large i ⟨hi,by simpa using agree⟩

theorem dimension [Nonempty U] (pos : 0 < k) :
    At F A k d ↔ ∀ X : Finset U, Obstruction F A k X → X.card < d := by
  constructor
  · rintro learn X ⟨J,sub,_,core,fail⟩
    apply Nat.lt_of_not_ge
    intro large
    exact fail (on_sample learn large (fun i hi =>
      ⟨sub hi,fun u hu => (core u).mp hu i hi⟩))
  · intro bound
    apply of_samples
    intro X large ne
    by_contra fail
    have core : Core F (Fits F A X) X := by
      intro u
      constructor
      · exact fun h i hi => hi.2 u h
      · intro all
        by_contra absent
        exact fail ⟨fun _ => u,fun i hi => ⟨⟨0,pos⟩,all i hi,absent⟩⟩
    exact Nat.not_lt_of_ge large
      (bound X ⟨_,fun _ h => h.1,ne,core,fail⟩)

omit [DecidableEq U] in
theorem singleton (ne : J.Nonempty) (core : Core F J X) : ¬ Hit F J X 1 := by
  rintro ⟨g,h⟩
  have all (i : I) (hi : i ∈ J) : g 0 ∈ F i := by
    obtain ⟨r,good,_⟩ := h i hi
    rwa [Subsingleton.elim (0 : Fin 1) r]
  obtain ⟨i,hi⟩ := ne
  obtain ⟨r,_,miss⟩ := h i hi
  apply miss
  rw [Subsingleton.elim r (0 : Fin 1)]
  exact (core _).mpr all

#print axioms on_sample
#print axioms of_samples
#print axioms dimension
#print axioms singleton
end ListGen
