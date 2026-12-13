import Markers

/-! Private tails are disjoint even arithmetic progressions. Markers use odd lengths. -/
namespace ListGen.Unary

def scale (a t : ℕ) := 2^(a+1)*(2*t+1)

theorem even (a t : ℕ) : 2 ∣ scale a t :=
  (show 2 ∣ 2^(a+1) by simpa using Nat.pow_dvd_pow 2 (show 1 ≤ a+1 by omega)).trans (Nat.dvd_mul_right _ _)

theorem bound {a b t u : ℕ} (eq : scale a t = scale b u) : b ≤ a := by
  by_contra! lt
  have dvd : 2^(a+1+1) ∣ 2^(b+1)*(2*u+1) :=
    (Nat.pow_dvd_pow 2 (by omega)).trans (Nat.dvd_mul_right _ _)
  unfold scale at eq
  rw [← eq,Nat.pow_succ _ (a+1)] at dvd
  exact Nat.not_two_dvd_bit1 t (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) dvd)

theorem unique {a b t u : ℕ} (eq : scale a t = scale b u) : a = b ∧ t = u := by
  have ab := le_antisymm (bound eq.symm) (bound eq)
  subst b
  have h := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) eq
  exact ⟨rfl,by omega⟩

theorem residue (a n : ℕ) :
    (∃ t, scale a t = n) ↔ n % (2^(a+1)*2) = 2^(a+1) := by
  have pos : 0 < 2^(a+1) := Nat.pow_pos (by decide)
  have step (t : ℕ) : scale a t = 2^(a+1)*2*t + 2^(a+1) := by
    simp only [scale, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  constructor
  · rintro ⟨t,rfl⟩
    rw [step,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  · intro h
    refine ⟨n / (2^(a+1)*2),?_⟩
    have aux := Nat.div_add_mod n (2^(a+1)*2)
    rw [h] at aux
    rwa [step]

variable {V E : Type} (idV : V → ℕ) (idB : E × ℕ → ℕ)

def size : Item V E → ℕ
  | .inl (v,t) => scale (idV v) t
  | .inr b => 2 * idB b + 1

def code (x : Item V E) : List Unit := List.replicate (size idV idB x) ()

theorem injective (hv : Function.Injective idV) (hb : Function.Injective idB) :
    Function.Injective (code idV idB) := by
  intro x y eq
  have h : size idV idB x = size idV idB y := by
    simpa only [code,List.length_replicate] using congrArg List.length eq
  rcases x with ⟨v,t⟩|p <;> rcases y with ⟨w,u⟩|q <;> simp only [size] at h
  · obtain ⟨a,b⟩ := unique h
    rw [hv a,b]
  · exact (Nat.not_two_dvd_bit1 (idB q) (h ▸ even (idV v) t)).elim
  · exact (Nat.not_two_dvd_bit1 (idB p) (h.symm ▸ even (idV w) u)).elim
  · rw [hb (show idB p = idB q by omega)]

#print axioms unique
#print axioms residue
#print axioms injective
end ListGen.Unary
