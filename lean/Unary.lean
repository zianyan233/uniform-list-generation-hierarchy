import Cubes
import Codes
import Regular

/-! Uniformly finite marker sets at each vertex and an ultimately periodic tail. -/
namespace ListGen.Unary
open Combinatorics Cube Finset

variable {k : ℕ} (i : Vertex k → ℕ) (j : Edge k × ℕ → ℕ)

def family (v : Vertex k) : Set Word := code i j '' (scheme k).lang v

/-- At a fixed vertex the admissible markers all come from one finite cube. -/
theorem bounded (p : ℕ × ℕ) :
    ∃ B : ℕ, ∀ e : Edge k, e.1 = p → ∀ t < e.1.1, 2 * j (e,t) + 1 < B := by
  let L := Line (Fin k) (Fin p.2)
  let _ : Fintype L := Fintype.ofInjective Line.idxFun (fun _ _ h => Line.ext h)
  let fee : L × Fin p.1 → ℕ := fun x => 2 * j (⟨p,x.1⟩,x.2.val) + 1
  refine ⟨univ.sup fee + 1,?_⟩
  rintro ⟨q,l⟩ h t ht
  change q = p at h
  subst q
  exact Nat.lt_succ_of_le (le_sup (f:=fee) (mem_univ (l,⟨t,ht⟩)))

theorem tail (v : Vertex k) :
    ∃ B : ℕ, ∀ w : Word, B ≤ w.length →
      (w ∈ family i j v ↔ ∃ t : ℕ, scale (i v) t = w.length) := by
  obtain ⟨B,hB⟩ := bounded j v.1
  refine ⟨B,?_⟩
  intro w hw
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases x with ⟨u,t⟩|⟨e,t⟩
    · change u = v at hx
      subst u
      exact ⟨t, by simp [code,size]⟩
    · obtain ⟨small,r,hr⟩ := hx
      have eq : e.1 = v.1 := congrArg Sigma.fst hr
      have bad := hB _ eq t small
      simp only [code,List.length_replicate,size] at hw
      exact (Nat.not_lt_of_ge hw bad).elim
  · rintro ⟨t,eq⟩
    exact ⟨Sum.inl (v,t),rfl,by_length (by simpa only [code,List.length_replicate,size] using eq)⟩

theorem regular_language (v : Vertex k) : Language.IsRegular (family i j v) := by
  obtain ⟨B,h⟩ := tail i j v
  refine regular _ B (2^(i v+1)*2) (2^(i v+1)) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)) ?_
  intro w hw
  exact (h w hw).trans (residue (i v) w.length)

theorem almost_disjoint (hi : Function.Injective i) (u v : Vertex k) (ne : u ≠ v) :
    (family i j u ∩ family i j v).Finite := by
  obtain ⟨B,h⟩ := tail i j u
  obtain ⟨C,g⟩ := tail i j v
  let bound := range (B+C)
  refine Set.Finite.of_injOn (f:=List.length) ?_ (fun x _ y _ e => by_length e) bound.finite_toSet
  intro w hw
  change w.length ∈ range (B+C)
  apply mem_range.mpr
  by_contra! big
  obtain ⟨a,ha⟩ := (h w (by omega)).mp hw.1
  obtain ⟨b,hb⟩ := (g w (by omega)).mp hw.2
  exact ne (hi (unique (ha.trans hb.symm)).1)

#print axioms bounded
#print axioms tail
#print axioms regular_language
#print axioms almost_disjoint
end ListGen.Unary
