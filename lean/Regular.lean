import Mathlib.Computability.DFA

/-! Explicit unary DFA: clipped length and exact residue, over finite states. -/
namespace ListGen.Unary

abbrev Word := List Unit

theorem by_length {x y : Word} (h : x.length = y.length) : x=y :=
  List.ext_get h (fun _ _ _ => Subsingleton.elim _ _)

theorem regular (L : Set Word) (B p a : ℕ) (pp : 0 < p)
    (tail : ∀ w : Word, B ≤ w.length → (w ∈ L ↔ w.length % p = a)) :
    Language.IsRegular L := by
  let Q := Fin (B+1) × Fin p
  let D : DFA Unit Q := {
    step := fun s _ => (⟨min (s.1.val+1) B, by omega⟩,
      ⟨(s.2.val+1)%p,Nat.mod_lt _ pp⟩)
    start := (⟨0, Nat.succ_pos _⟩,⟨0,pp⟩)
    accept := {s | if s.1.val < B then List.replicate s.1.val () ∈ L else s.2.val = a}
  }
  have track (w : Word) :
      (D.eval w).1.val = min w.length B ∧ (D.eval w).2.val = w.length % p := by
    induction w using List.reverseRecOn with
    | nil => simp [D,DFA.eval]
    | append_singleton w u ih =>
      rw [DFA.eval_append_singleton,List.length_append,List.length_singleton]
      change min ((D.eval w).1.val+1) B = min (w.length+1) B ∧
        ((D.eval w).2.val+1)%p = (w.length+1)%p
      rw [ih.1,ih.2,Nat.mod_add_mod]
      omega
  refine ⟨Q,inferInstance,D,Language.ext ?_⟩
  intro w
  rw [DFA.mem_accepts]
  change (if (D.eval w).1.val < B then List.replicate (D.eval w).1.val () ∈ L
          else (D.eval w).2.val = a) ↔ w ∈ L
  rw [(track w).1,(track w).2]
  by_cases h : w.length < B
  · rw [min_eq_left h.le,if_pos h]
    exact iff_of_eq (congrArg (· ∈ L) (by_length (by simp)))
  · rw [min_eq_right (not_lt.mp h),if_neg (Nat.lt_irrefl _)]
    exact (tail w (not_lt.mp h)).symm

#print axioms by_length
#print axioms regular
end ListGen.Unary
