import Q484.CrystalFull.TransportArrowAbsolute
import Q484.CrystalFull.TransportArrowRelative
namespace Q484.Crystal
open CategoryTheory AlgebraicGeometry
universe u
noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]
variable {R k : Type u} [CommRing R] [CommRing k]

theorem transportArrowSpecZero (hp : (p : R) = 0) :
    (p : Γ(Spec (.of R),⊤)) = 0 := by
  rw [← map_natCast (Scheme.ΓSpecIso (.of R)).inv.hom, hp, map_zero]

theorem transportArrowSpec (n : ℕ) (hp : (p : R) = 0)
    (g : R →+* R) (hg : ∀ x, g x = x ^ (p^n)) :
    Spec.map (CommRingCat.ofHom g) =
      (transportArrowAbsoluteNat n (Spec (.of R)) (transportArrowSpecZero hp)).app
        (Over.mk (𝟙 (Spec (.of R)))) := by
  apply (cancel_mono (Spec (.of R)).isoSpec.hom).mp
  rw [← Scheme.isoSpec_hom_naturality, ← Scheme.isoSpec_hom_naturality]
  congr 2
  apply (cancel_mono (Scheme.ΓSpecIso (.of R)).hom).mp
  rw [Scheme.ΓSpecIso_naturality]
  ext x
  change g ((Scheme.ΓSpecIso (.of R)).hom.hom x) =
    (Scheme.ΓSpecIso (.of R)).hom.hom (x ^ (p^n))
  rw [hg,map_pow]

def transportArrowScheme (n : ℕ) (hp : (p : R) = 0)
    (red : R →+* k) (sec : k →+* R) (fac : ∀ x, sec (red x) = x ^ (p^n)) :
    𝟭 (Over (Spec (.of R))) ⟶ Over.pullback (Spec.map (CommRingCat.ofHom red)) ⋙
      Over.pullback (Spec.map (CommRingCat.ofHom sec)) := by
  apply transportArrowRelativeOn _ _
    (transportArrowAbsoluteNat n (Spec (.of R)) (transportArrowSpecZero hp))
  rw [← Spec.map_comp]
  exact transportArrowSpec n hp (sec.comp red) fac

#print axioms transportArrowScheme
end
end Q484.Crystal
