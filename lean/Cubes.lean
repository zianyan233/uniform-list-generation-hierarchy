import Markers
import Mathlib.Combinatorics.HalesJewett

/-! Disjoint finite Hales–Jewett cubes. Multiplicity is independent of dimension. -/
namespace ListGen.Cube
open Combinatorics
variable {α ι : Type}

theorem distinct (l : Line α ι) : Function.Injective (fun a => l a) := by
  intro a b h
  obtain ⟨i,hi⟩ := l.proper
  simpa only [Line.coe_apply,hi,Option.getD_none] using congrFun h i

/-- Two unequal words determine every wildcard and every fixed letter. -/
theorem determined (l z : Line α ι) {a b c d : α} (ab : a ≠ b)
    (ac : l a = z c) (bd : l b = z d) : l = z := by
  have cd : c ≠ d := fun eq =>
    ab (distinct l (ac.trans ((congrArg (fun x => z x) eq).trans bd.symm)))
  apply Line.ext
  funext i
  have ha := congrFun ac i
  have hb := congrFun bd i
  rw [Line.coe_apply, Line.coe_apply] at ha hb
  cases h : l.idxFun i <;> cases h' : z.idxFun i <;>
    simp [h,h'] at ha hb ⊢ <;> grind

abbrev Vertex (k : ℕ) := Σ p : ℕ × ℕ, Fin p.2 → Fin k
abbrev Edge (k : ℕ) := Σ p : ℕ × ℕ, Line (Fin k) (Fin p.2)

variable {k m : ℕ}
def row (e : Edge k) (a : Fin k) : Vertex k := ⟨e.1,e.2 a⟩

def scheme (k : ℕ) : Design (Vertex k) (Edge k) k where
  row := row
  copies := fun e => e.1.1
  inj := by
    intro e a b h
    exact distinct e.2 (eq_of_heq (Sigma.mk.inj h).2)
  unique := by
    rintro ⟨p,l⟩ ⟨q,z⟩ a b c d ab ac bd
    have eq : p = q := (Sigma.mk.inj ac).1
    subst q
    exact congrArg (Sigma.mk p)
      (determined l z ab (eq_of_heq (Sigma.mk.inj ac).2) (eq_of_heq (Sigma.mk.inj bd).2))

theorem ramsey (k m : ℕ) : (scheme k).Ramsey m := by
  intro color n
  obtain ⟨ι,fin,h⟩ := Line.exists_mono_in_high_dimension (Fin k) (Fin m)
  let p : ℕ × ℕ := (n,Fintype.card ι)
  let e : Fin p.2 ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨l,r,mono⟩ := h (fun w => color ⟨p,w ∘ e⟩)
  have proper : ∃ i, l.idxFun (e i) = none := by
    obtain ⟨x,hx⟩ := l.proper
    obtain ⟨i,rfl⟩ := e.surjective x
    exact ⟨i,hx⟩
  let z : Line (Fin k) (Fin p.2) := ⟨l.idxFun ∘ e,proper⟩
  exact ⟨⟨p,z⟩,le_rfl,r,mono⟩

theorem vertices (k : ℕ) : Countable (Vertex k) ∧ Infinite (Vertex k) := by
  refine ⟨inferInstance, Infinite.of_injective
    (fun n : ℕ => (⟨(n,0),Fin.elim0⟩ : Vertex k)) ?_⟩
  exact fun _ _ h => congrArg Prod.fst (Sigma.mk.inj h).1

theorem edges (k : ℕ) : Countable (Edge k) := by
  have (d : ℕ) : Countable (Line (Fin k) (Fin d)) :=
    Function.Injective.countable (f:=Line.idxFun) (fun _ _ h => Line.ext h)
  infer_instance

#print axioms distinct
#print axioms determined
#print axioms scheme
#print axioms ramsey
#print axioms vertices
#print axioms edges
end ListGen.Cube
