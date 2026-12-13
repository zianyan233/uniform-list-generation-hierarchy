import Stream
import Padding
import Unary
import Recode

/-! End-to-end separation over a single-letter alphabet. -/
namespace ListGen
open Cube Unary

variable {I U : Type} [DecidableEq U]
variable {F : I → Set U} {A : Set I} {k d : ℕ}

theorem stream_dimension [Nonempty U] (pos : 0 < k) (pd : 0 < d) :
    OnStreams F A k d ↔ ∀ X : Finset U, Obstruction F A k X → X.card < d := by
  rw [← stream_iff pd,dimension pos]

theorem one_color : Uniform F Set.univ 1 ↔ Cover F 1 1 := by
  refine ⟨fun h => ?_,pool⟩
  exact ⟨fun _ => Set.univ,fun _ => ⟨0,Set.mem_univ _⟩,fun _ => h⟩

/-- Fixed enumeration version: no special ordering of labels is presumed. -/
theorem fixed (pos : 0 < k) (i : Vertex k → ℕ) (j : Edge k × ℕ → ℕ)
    (hi : Function.Injective i) (hj : Function.Injective j) :
    let L := family i j
    Function.Injective L ∧ (∀ v, (L v).Infinite) ∧
    (∀ v, Language.IsRegular (L v)) ∧ (∀ v w, v ≠ w → (L v ∩ L w).Finite) ∧
    OnStreams L Set.univ k 1 ∧ ∀ m s, s < k → ¬ Cover L m s := by
  classical
  have : Infinite (Vertex k) := (vertices k).2
  have enc := Unary.injective i j hi hj
  refine ⟨(Set.image_injective.mpr enc).comp (scheme k).injective,?_,
    regular_language i j,almost_disjoint i j hi,?_,?_⟩
  · exact fun v => ((scheme k).infinite v).image enc.injOn
  · exact (stream_iff (by decide)).mp ((injective_code enc).mpr ((scheme k).upper pos))
  · intro m s lt cover
    exact (scheme k).separate (ramsey k m) lt ((cover_code enc m).mp cover)

/-- The collection is countably infinite, injectively indexed, UUS, unary
regular and pairwise almost disjoint. A list of size k succeeds immediately;
no finite number of classes with any smaller list bound suffices. -/
theorem hierarchy (k : ℕ) (two : 2 ≤ k) :
    ∃ (V : Type) (L : V → Set (List Unit)), Countable V ∧ Infinite V ∧
    Function.Injective L ∧ (∀ v, (L v).Infinite) ∧
    (∀ v, Language.IsRegular (L v)) ∧ (∀ v w, v ≠ w → (L v ∩ L w).Finite) ∧
    OnStreams L Set.univ k 1 ∧ ∀ m s, s < k → ¬ Cover L m s := by
  have : Countable (Edge k) := edges k
  obtain ⟨i,hi⟩ := Countable.exists_injective_nat (Vertex k)
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat (Edge k × ℕ)
  exact ⟨Vertex k,family i j,(vertices k).1,(vertices k).2,
    fixed (by omega) i j hi hj⟩

theorem converse_fails (k : ℕ) (two : 2 ≤ k) :
    ∃ (V : Type) (L : V → Set (List Unit)), Countable V ∧ Infinite V ∧
    Function.Injective L ∧ (∀ v, (L v).Infinite) ∧ (∀ v, Language.IsRegular (L v)) ∧
    Uniform L Set.univ k ∧ ¬ Cover L k 1 := by
  obtain ⟨V,L,hV,hI,inj,inf,reg,_,up,down⟩ := hierarchy k two
  exact ⟨V,L,hV,hI,inj,inf,reg,⟨1,by decide,(stream_iff (by decide)).mpr up⟩,
    down k 1 (by omega)⟩

#print axioms stream_dimension
#print axioms one_color
#print axioms fixed
#print axioms hierarchy
#print axioms converse_fails
end ListGen
