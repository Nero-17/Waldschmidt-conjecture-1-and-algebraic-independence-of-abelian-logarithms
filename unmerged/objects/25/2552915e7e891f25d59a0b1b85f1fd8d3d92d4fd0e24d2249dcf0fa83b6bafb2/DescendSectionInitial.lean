import Q484.HeightFull.DescendSectionEnd
import Q484.HeightFull.N6Spread
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem descendSectionInitial {S T : Scheme.{0}} {I : Type} [Finite I] {X : Over T} {Y : Over S}
    (β : T ⟶ S) (π : X ⟶ Over.mk (pullback.fst β (∏ᶜ fun _ : I => Y).hom))
    {n : ℕ} (V : Fin n → (∏ᶜ fun _ : I => Y).left.Opens)
    (lift : ∀ j, (pullback.snd β (∏ᶜ fun _ : I => Y).hom ⁻¹ᵁ V j).toScheme ⟶ X.left)
    (hsec : ∀ j, lift j ≫ π.left = (pullback.snd β (∏ᶜ fun _ : I => Y).hom ⁻¹ᵁ V j).ι) :
    let s := (descendPowerStage β I Y).hom.left ≫ pullback.snd β (∏ᶜ fun _ : I => Y).hom
    ∃ l : ∀ j, (s ⁻¹ᵁ V j).toScheme ⟶ X.left,
      ∀ j, l j ≫ (π ≫ (descendPowerStage β I Y).inv).left = (s ⁻¹ᵁ V j).ι := by
  intro s
  let f := (descendPowerStage β I Y).hom.left
  let U := fun j => pullback.snd β (∏ᶜ fun _ : I => Y).hom ⁻¹ᵁ V j
  refine ⟨fun j => (f ∣_ U j) ≫ lift j, ?_⟩
  intro j
  have he : (f ∣_ U j) ≫ (U j).ι = (f ⁻¹ᵁ U j).ι ≫ f := (isPullback_morphismRestrict f (U j)).w
  rw [Over.comp_left, Category.assoc, ← Category.assoc (lift j), hsec, ← Category.assoc, he,
    Category.assoc]
  unfold f
  rw [← Over.comp_left,Iso.hom_inv_id,Over.id_left,Category.comp_id]
  rfl

theorem descendSectionProjection {R K I : Type} [CommRing R] [Field K] [Algebra R K] [Finite I]
    {T : Scheme.{0}} {β : T ⟶ Spec (.of R)} {k : Spec (.of K) ⟶ T}
    (h : k ≫ β = goodOpenSpec R K) {X : Over T} {Y : Over (Spec (.of R))}
    {G B : Over (Spec (.of K))} (arrow : G ⟶ (∏ᶜ fun _ : I => B))
    (π : X ⟶ Over.mk (pullback.fst β (∏ᶜ fun _ : I => Y).hom))
    (e : G ≅ (Over.pullback k).obj X) (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y)
    (hp : e.hom.left ≫ pullback.fst X.hom k ≫ π.left ≫ pullback.snd β (∏ᶜ fun _ : I => Y).hom =
      arrow.left ≫ (actionRankPowerIso I d).hom.left ≫
        pullback.fst (∏ᶜ fun _ : I => Y).hom (goodOpenSpec R K)) {U : Scheme.{0}}
    (u : U ⟶ T) (l : Spec (.of K) ⟶ U) (hl : l ≫ u = k) :
    let q := (Over.pullback u).map (π ≫ (descendPowerStage β I Y).inv) ≫
      (descendProducts u I ((Over.pullback β).obj Y)).inv
    ∀ j : I,
    (arrow ≫ Pi.π (fun _ : I => B) j) ≫
      ((d ≪≫ (goodOpenIso Y β k _ h).symm) ≪≫
        (goodOpenIso ((Over.pullback β).obj Y) u l k hl).symm).hom =
    (e ≪≫ (goodOpenIso X u l k hl).symm).hom ≫
      (Over.pullback l).map (q ≫ Pi.π (fun _ : I =>
        (Over.pullback u).obj ((Over.pullback β).obj Y)) j) := by
  intro q j
  have hπ : (descendProducts u I ((Over.pullback β).obj Y)).inv ≫
      Pi.π (fun _ : I => (Over.pullback u).obj ((Over.pullback β).obj Y)) j =
      (Over.pullback u).map (Pi.π (fun _ : I => (Over.pullback β).obj Y) j) := by
    rw [← descendProducts_hom_π u I ((Over.pullback β).obj Y) j, Iso.inv_hom_id_assoc]
  unfold q
  rw [Category.assoc ((Over.pullback u).map _), hπ, ← Functor.map_comp]
  exact n6Spread h arrow π e d hp u l hl j

#print axioms descendSectionInitial
#print axioms descendSectionProjection
end Q484.HeightFull
