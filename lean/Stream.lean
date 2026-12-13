import Uniform

/-! The first distinct-sample crossing and all later rounds (Definition 3). -/
namespace ListGen
open Finset
variable {I U : Type} [DecidableEq U]
variable {F : I → Set U} {A : Set I} {k d : ℕ}

def history (x : ℕ → U) (s : ℕ) := List.ofFn (fun i : Fin s => x i)

def OnStreams (F : I → Set U) (A : Set I) (k d : ℕ) : Prop :=
  ∃ G : List U → Fin k → U, ∀ i ∈ A, ∀ x : ℕ → U, (∀ t, x t ∈ F i) →
    ∀ t, (history x t).toFinset.card = d → ∀ s ≥ t,
    ∃ r, G (history x s) r ∈ F i ∧ G (history x s) r ∉ history x s

theorem crossing (x : ℕ → U) (s : ℕ) (h : d ≤ (history x s).toFinset.card) :
    ∃ t ≤ s, (history x t).toFinset.card = d := by
  induction s with
  | zero =>
    simp [history] at h
    exact ⟨0, le_rfl, by simp [history,h]⟩
  | succ s ih =>
    by_cases early : d ≤ (history x s).toFinset.card
    · obtain ⟨t,ht,eq⟩ := ih early
      exact ⟨t, Nat.le.step ht, eq⟩
    · have step : (history x (s+1)).toFinset =
          insert (x s) (history x s).toFinset := by
        unfold history
        rw [List.ofFn_succ',List.concat_eq_append]
        ext u
        simp [Fin.last]
      have a := card_insert_le (x s) (history x s).toFinset
      refine ⟨s+1,le_rfl,?_⟩
      rw [step] at h ⊢
      omega

theorem stream_iff (pos : 0 < d) : At F A k d ↔ OnStreams F A k d := by
  constructor
  · rintro ⟨G,works⟩
    refine ⟨G,?_⟩
    intro i hi x ok t reach s later
    have sub : (history x t).toFinset ⊆ (history x s).toFinset := by
      intro u hu
      simp only [history,List.mem_toFinset,List.mem_ofFn] at hu ⊢
      obtain ⟨j,rfl⟩ := hu
      exact ⟨Fin.castLE later j,rfl⟩
    refine works _ (reach ▸ card_le_card sub) i hi ?_
    intro u hu
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    exact ok j
  · rintro ⟨G,works⟩
    refine ⟨G,?_⟩
    intro h size i hi agree
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le pos size)
    let x : ℕ → U := fun t => if ht : t < h.length then h[t] else z
    have extn : history x h.length = h := by
      have eq : (fun t : Fin h.length => x t) = h.get := by
        funext t
        simp [x,t.isLt]
      exact (congrArg List.ofFn eq).trans (List.ofFn_get h)
    have ok (t : ℕ) : x t ∈ F i := by
      apply agree
      dsimp [x]
      split
      · exact List.getElem_mem _
      · exact List.mem_toFinset.mp hz
    obtain ⟨t,ht,reach⟩ := crossing (d:=d) x h.length (by rwa [extn])
    simpa only [extn] using works i hi x ok t reach h.length ht

#print axioms crossing
#print axioms stream_iff
end ListGen
