import Q484.HeightFull.DescendProducts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

theorem descendSectionBase {S T W : Scheme.{0}} (β : T ⟶ S)
    {X D : Over S} {A : Over T} (π : X ⟶ D) (e : A ≅ (Over.pullback β).obj D)
    (s : D.left ⟶ W) (V : W.Opens)
    (lift : (s ⁻¹ᵁ V).toScheme ⟶ X.left) (hsec : lift ≫ π.left = (s ⁻¹ᵁ V).ι) :
    let b := e.hom.left ≫ pullback.fst D.hom β ≫ s
    ∃ l : (b ⁻¹ᵁ V).toScheme ⟶ ((Over.pullback β).obj X).left,
      l ≫ ((Over.pullback β).map π ≫ e.inv).left = (b ⁻¹ᵁ V).ι := by
  intro b
  let f := e.hom.left ≫ pullback.fst D.hom β
  let U := s ⁻¹ᵁ V
  let L := f ⁻¹ᵁ U
  let a := (f ∣_ U) ≫ lift
  have ha : a ≫ π.left = L.ι ≫ f := by
    unfold a
    rw [Category.assoc,hsec]
    exact (isPullback_morphismRestrict f U).w
  have hb : a ≫ X.hom = (L.ι ≫ e.hom.left ≫ pullback.snd D.hom β) ≫ β := by
    rw [← Over.w π, ← Category.assoc, ha]
    unfold f
    simp only [Category.assoc, pullback.condition]
  refine ⟨pullback.lift _ _ hb, ?_⟩
  have h : pullback.lift _ _ hb ≫ ((Over.pullback β).map π).left = L.ι ≫ e.hom.left := by
    apply pullback.hom_ext
    · rw [Category.assoc, show ((Over.pullback β).map π).left ≫ pullback.fst D.hom β =
          pullback.fst X.hom β ≫ π.left from pullback.lift_fst _ _ _,
          ← Category.assoc,pullback.lift_fst,ha,Category.assoc]
    · rw [Category.assoc, show ((Over.pullback β).map π).left ≫ pullback.snd D.hom β =
          pullback.snd X.hom β from pullback.lift_snd _ _ _,pullback.lift_snd,Category.assoc]
  rw [Over.comp_left, ← Category.assoc, h, Category.assoc, ← Over.comp_left,
    Iso.hom_inv_id, Over.id_left, Category.comp_id]
  rfl

theorem descendSectionEnd {S T W : Scheme.{0}} {I : Type} [Finite I] {X Y : Over S}
    (β : T ⟶ S) (π : X ⟶ (∏ᶜ fun _ : I => Y)) (s : (∏ᶜ fun _ : I => Y).left ⟶ W)
    {n : ℕ} (V : Fin n → W.Opens) (lift : ∀ j, (s ⁻¹ᵁ V j).toScheme ⟶ X.left)
    (hsec : ∀ j, lift j ≫ π.left = (s ⁻¹ᵁ V j).ι) :
    let b := (descendProducts β I Y).hom.left ≫ pullback.fst (∏ᶜ fun _ : I => Y).hom β ≫ s
    let p := (Over.pullback β).map π ≫ (descendProducts β I Y).inv
    ∃ l : ∀ j, (b ⁻¹ᵁ V j).toScheme ⟶ ((Over.pullback β).obj X).left,
      ∀ j, l j ≫ p.left = (b ⁻¹ᵁ V j).ι := by
  intro b p
  exact Classical.axiomOfChoice (β := fun j => (b ⁻¹ᵁ V j).toScheme ⟶ ((Over.pullback β).obj X).left)
    (r := fun j t => t ≫ p.left = (b ⁻¹ᵁ V j).ι)
    (fun j => descendSectionBase β π (descendProducts β I Y) s (V j) (lift j) (hsec j))

#print axioms descendSectionEnd
end Q484.HeightFull
