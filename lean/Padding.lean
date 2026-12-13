import Uniform

/-! Exactly k distinct fresh outputs give the same notion. -/
namespace ListGen
open Finset
variable {I U : Type} [DecidableEq U] [Infinite U]
variable {F : I → Set U} {A : Set I} {k d : ℕ}

theorem fill (X : Finset U) (g : Fin k → U) :
    ∃ h : Fin k → U, Function.Injective h ∧ (∀ r, h r ∉ X) ∧
      ∀ r, g r ∉ X → ∃ j, h j = g r := by
  let B := (univ.image g) \ X
  obtain ⟨T,tfree,tc⟩ := X.finite_toSet.infinite_compl.exists_subset_card_eq k
  have card : B.card ≤ k := by
    refine (card_le_card (show B ⊆ univ.image g from sdiff_subset)).trans ?_
    simpa using (card_image_le (f:=g) (s:=univ))
  have big : k ≤ (B ∪ T).card := tc ▸ card_le_card (subset_union_right (s₁:=B) (s₂:=T))
  obtain ⟨S,bs,su,sc⟩ := exists_subsuperset_card_eq subset_union_left card big
  let e : S ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using sc)
  refine ⟨fun r => (e.symm r).val, fun _ _ eq => e.symm.injective (Subtype.ext eq),?_,?_⟩
  · intro r
    rcases mem_union.mp (su (e.symm r).property) with a|a
    · exact (mem_sdiff.mp a).2
    · exact tfree a
  · intro r hr
    have a : g r ∈ S := bs (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),hr⟩)
    exact ⟨e ⟨g r,a⟩,by simp⟩

theorem distinct : At F A k d ↔
    ∃ G : List U → Fin k → U, (∀ h, Function.Injective (G h)) ∧
    (∀ h r, G h r ∉ h) ∧ ∀ h : List U, d ≤ h.toFinset.card →
    ∀ i ∈ A, (∀ u ∈ h, u ∈ F i) → ∃ r, G h r ∈ F i := by
  constructor
  · rintro ⟨G,ok⟩
    choose H inj miss keep using fun l : List U => fill l.toFinset (G l)
    refine ⟨H,inj,fun l r => by simpa using miss l r,?_⟩
    intro l bound i hi agree
    obtain ⟨r,a,b⟩ := ok l bound i hi agree
    obtain ⟨j,eq⟩ := keep l r (by simpa using b)
    exact ⟨j,eq.symm ▸ a⟩
  · rintro ⟨G,_,miss,ok⟩
    refine ⟨G,?_⟩
    intro l bound i hi agree
    obtain ⟨r,a⟩ := ok l bound i hi agree
    exact ⟨r,a,miss _ _⟩

#print axioms fill
#print axioms distinct
end ListGen
