import Q484.HeightFull.ActualVectorAtlasProduct
import Q484.HeightFull.ActualBostKernelExtension

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
variable {S X D T : Scheme.{0}} {U V : S.Opens} {π : X ⟶ S}
  {i : 𝔸(Unit; U.toScheme) ⟶ X} {j : 𝔸(Unit; V.toScheme) ⟶ X}
  (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)

include hj in
private theorem actualBostKernelRead {B : D.Opens} (a : T ⟶ B.toScheme)
    (p : T ⟶ V.toScheme) (x : Input U V B.toScheme) (q : B.toScheme ⟶ V.toScheme)
    (hx : x = .inr q) (u : Γ(B.toScheme,⊤)) (z : Γ(T,⊤))
    (h : a ≫ represented U V i j x u = homOfVector p (fun _ : Unit => z) ≫ j) :
    a.appTop u = z := by
  rw [← represented_pre,hx] at h
  change homOfVector (a ≫ q) (fun _ : Unit => a.appTop u) ≫ j =
    homOfVector p (fun _ : Unit => z) ≫ j at h
  have eq := congrArg (fun r => r ≫ π) h
  dsimp only at eq
  rw [Category.assoc,Category.assoc (homOfVector p _),← hj.w,
    ← Category.assoc,← Category.assoc (homOfVector p _),homOfVector_over,
    homOfVector_over] at eq
  have hp : a ≫ q = p := (cancel_mono V.ι).mp eq
  rw [hp] at h
  exact coord_eq V j π hj p h

include hj in
theorem actualBostKernelPatch {B : D.Opens} {f g m : D ⟶ X}
    (c : Correction U V π f g B) (r : Γ(B.toScheme,⊤))
    (comp : Computes i j c r) (u v q : B.toScheme ⟶ V.toScheme)
    (hu : c.first = .inr u) (hv : c.secondInput = .inr v)
    (out : B.ι ≫ m = homOfVector q (fun _ : Unit => r) ≫ j)
    (a : T ⟶ B.toScheme) (p : T ⟶ V.toScheme) (z w : Γ(T,⊤))
    (hf : a ≫ B.ι ≫ f = homOfVector p (fun _ : Unit => z) ≫ j)
    (hg : a ≫ B.ι ≫ g = homOfVector p (fun _ : Unit => w) ≫ j)
    (hm : (a ≫ B.ι ≫ m) ≫ π = p ≫ V.ι)
    (zero : a.appTop c.value = 0) :
    a ≫ B.ι ≫ m = homOfVector p (fun _ : Unit => z+w) ≫ j := by
  obtain ⟨x,y,hx,hy,rfl⟩ := comp
  have ex := actualBostKernelRead hj a p c.first u hu x z (i := i) (by rw [hx,hf])
  have ey := actualBostKernelRead hj a p c.secondInput v hv y w (i := i) (by rw [hy,hg])
  rw [out,← Category.assoc,pullCoord,map_add,map_add,ex,ey,zero,add_zero] at hm ⊢
  rw [Category.assoc,← hj.w,← Category.assoc,homOfVector_over] at hm
  rw [(cancel_mono V.ι).mp hm]

#print axioms actualBostKernelPatch
end Q484.HeightFull
