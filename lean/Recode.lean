import Closure

/-! Relabelling the universe by any injective map, even with unused names. -/
namespace ListGen
variable {I U W : Type} [DecidableEq U] [DecidableEq W]
variable {F : I → Set U} {A : Set I} {k d : ℕ} {f : U → W}

theorem mapped (l : List U) : (l.map f).toFinset = l.toFinset.image f := by
  ext u
  simp

theorem injective_code [Nonempty U] (hf : Function.Injective f) :
    At (fun i => f '' F i) A k d ↔ At F A k d := by
  let g := Function.invFun f
  have gf : Function.LeftInverse g f := Function.leftInverse_invFun hf
  constructor
  · rintro ⟨G,ok⟩
    refine ⟨fun l r => g (G (l.map f) r),?_⟩
    intro l size i hi agree
    have large : d ≤ (l.map f).toFinset.card := by
      rwa [mapped,Finset.card_image_of_injective _ hf]
    have valid : ∀ u ∈ l.map f, u ∈ f '' F i := by
      intro u h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact ⟨v,agree _ hv,rfl⟩
    obtain ⟨r,⟨x,good,eq⟩,miss⟩ := ok (l.map f) large i hi valid
    refine ⟨r,?_⟩
    dsimp only
    rw [← eq,gf x]
    exact ⟨good,fun h => miss (List.mem_map.mpr ⟨x,h,eq⟩)⟩
  · rintro ⟨G,ok⟩
    refine ⟨fun l r => f (G (l.map g) r),?_⟩
    intro l size i hi agree
    have back : ∀ w ∈ l, f (g w) = w := by
      intro w hw
      obtain ⟨x,_,rfl⟩ := agree w hw
      rw [gf x]
    have large : d ≤ (l.map g).toFinset.card := by
      have recover : (l.map g).map f = l := by
        rw [List.map_map,List.map_congr_left (f:=f ∘ g) (g:=id) (fun w hw => back w hw),List.map_id_fun,id_eq]
      have eq := congrArg (fun l => l.toFinset.card) recover
      simp only [mapped (f:=f),Finset.card_image_of_injective _ hf] at eq
      exact le_trans size eq.ge
    have valid : ∀ u ∈ l.map g, u ∈ F i := by
      intro u h
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      obtain ⟨x,hx,rfl⟩ := agree w hw
      rwa [gf x]
    obtain ⟨r,good,miss⟩ := ok (l.map g) large i hi valid
    exact ⟨r,⟨_,good,rfl⟩,fun h => miss (List.mem_map.mpr ⟨_,h,gf _⟩)⟩

theorem cover_code [Nonempty U] (hf : Function.Injective f) (m : ℕ) :
    Cover (fun i => f '' F i) m k ↔ Cover F m k := by
  simp_rw [Cover, Uniform, injective_code hf]

#print axioms injective_code
#print axioms cover_code
end ListGen
