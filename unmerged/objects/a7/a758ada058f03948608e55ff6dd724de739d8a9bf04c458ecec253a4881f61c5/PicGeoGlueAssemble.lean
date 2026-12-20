import Q484.HeightFull.PicGeoGlueData
import Q484.HeightFull.PicGeoGlueCompose
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace

noncomputable def picGeoGlueData {S : Scheme} {J : Type} (U : J → S.Opens)
    (w : ∀ i j, Γ((U i ⊓ U j : S.Opens).toScheme, ⊤)ˣ)
    (diag : ∀ i, w i i = 1)
    (inv : ∀ i j, w j i = (inf_comm (U i) (U j) ▸ (w i j)⁻¹ :
      Γ((U j ⊓ U i : S.Opens).toScheme, ⊤)ˣ))
    (law : ∀ i j k, PicGeoUnitTriple (U i) (U j) (U k) (w i j) (w i k) (w j k)) :
    PicGeoGlueAtlas J where
  U i := 𝔸(Unit; (U i).toScheme)
  V i j := 𝔸(Unit; (U i ⊓ U j : S.Opens).toScheme)
  f i j := picGeoGlueFirst (U i) (U j)
  f_open i j := picGeoGlueFirst_open (U i) (U j)
  f_id i := picGeoGlueFirst_diag (U i)
  t i j := picGeoGlueSwap (U i) (U j) (w i j)
  t_id i := by rw [diag, picGeoGlueSwap_diag]
  t_inv i j := picGeoGlueSwap_inv (U i) (U j) _ _ (inv i j)
  compose i j k a b h := picGeoGlueCompose (U i) (U j) (U k) (w i j) (w i k) (w j k) (law i j k) a b h

#print axioms picGeoGlueData
end Q484.HeightFull

