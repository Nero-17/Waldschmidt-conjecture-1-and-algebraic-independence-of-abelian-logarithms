import Q484.HeightFull.DescendProjectionTail
import Q484.HeightFull.DescendProducts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 180000

theorem descendKernelProj {S T B : Scheme.{0}} {b : B ⟶ S} {t : T ⟶ S} {k : B ⟶ T}
    (h : k ≫ t = b) {I : Type} [Finite I] {X Y : Over S} {G A : Over B}
    (π : X ⟶ (∏ᶜ fun _ : I => Y)) (arrow : G ⟶ (∏ᶜ fun _ : I => A))
    (e : G ≅ (Over.pullback b).obj X) (d : A ≅ (Over.pullback b).obj Y)
    (hp : ∀ r, (arrow ≫ Pi.π (fun _ : I => A) r) ≫ d.hom =
      e.hom ≫ (Over.pullback b).map (π ≫ Pi.π (fun _ : I => Y) r)) :
    let F := Over.pullback t
    let p := F.map π ≫ (descendProducts t I Y).inv
    ∀ r, (arrow ≫ Pi.π (fun _ : I => A) r) ≫ (d ≪≫ (goodOpenIso Y t k b h).symm).hom =
      (e ≪≫ (goodOpenIso X t k b h).symm).hom ≫
        (Over.pullback k).map (p ≫ Pi.π (fun _ : I => F.obj Y) r) := by
  intro F p r
  have hc : p ≫ Pi.π (fun _ : I => F.obj Y) r = F.map (π ≫ Pi.π (fun _ : I => Y) r) := by
    unfold p
    rw [Category.assoc, ← descendProducts_hom_π t I Y r, Iso.inv_hom_id_assoc, F.map_comp]
  rw [hc]
  exact (descendProjectionTail h (π ≫ Pi.π (fun _ : I => Y) r)
    (arrow ≫ Pi.π (fun _ : I => A) r) e d (hp r).symm).symm

#print axioms descendKernelProj
end Q484.HeightFull
