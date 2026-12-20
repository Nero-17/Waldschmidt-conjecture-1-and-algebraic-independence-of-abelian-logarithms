import Q484.HeightFull.RankArchGroundUnit
import Q484.HeightFull.MarkedUnitSectionLift
import Q484.HeightFull.SigmaExtensionFrame
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {G T U B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj T] [IsCommMonObj T]
    [GrpObj B] [IsCommMonObj B]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "F" => Over.mk (fieldSpecMap K L)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

theorem rankStopSectionCenterBase (R : schemePoints G O) (f : G ⟶ T) [IsMonHom f]
    (p : T ⟶ B) [IsMonHom p] (incl : schemeTorus K Unit ⟶ T)
    (s : U ⟶ T) (n : ℕ) (m : Kˣ)
    (v : O ⟶ U) (h : ((Additive.ofMul ((n • R).toMul ≫ f) : schemePoints T O) -
      Additive.ofMul (v ≫ s)).toMul = unitSections K Unit (fun _ => Additive.ofMul m) ≫ incl)
    (κ : (mapFieldPoints (L:=L) p).ker ≃+ Additive Lˣ)
    (hi : ∀ a, (κ.symm a).val.toMul = unitPoint K L Unit (fun _ => a) ≫ incl)
    (sec : schemePoints B F → schemePoints T F) (hs : ∀ a, mapFieldPoints p (sec a) = a)
    (chart : ∃ b, (sec b).toMul = (fieldPointArrow K L ≫ v) ≫ s)
    {A C : Type} [AddCommGroup A] [AddCommGroup C] (D : SigmaExtension A L) (q : A)
    (φ : schemePoints B F →+ A)
    (hμ : ∀ a b, κ ⟨sec a + sec b - sec (a+b), by
      change mapFieldPoints p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q)
    (emb : A →+ C) (u : ℂ →+ C) (S : ℂ → ℂ)
    (log : A → ℂ) (law : ∀ a, u (log a) = emb a)
    (realize : ∀ a b c, algebraMap L ℂ ((D.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))
    {Λ quasi : ℤ × ℤ →+ ℂ} (sigma : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z) (z w c : ℂ)
    (center : algebraMap K ℂ (m : K) * sigmaInverse S z w = c) :
    let lift := (D.sectionLift q (mapFieldPoints p) κ sec hs φ hμ).comp (mapFieldPoints f)
    (D.coordinates emb u S log law realize sigma exactness).value q
      (lift (n • restrictPoints G (fieldPointArrow K L) R)) z w = c := by
  intro lift
  let embed := D.sectionLift q (mapFieldPoints p) κ sec hs φ hμ
  have hd := rankArchCentralDecomp R f v s n _ h embed
  rw [← Category.assoc (fieldPointArrow K L) (unitSections K Unit _) incl,
    MarkedProjectionData.hpUnitBaseChange] at hd
  obtain ⟨b,hb⟩ := chart
  let a := Additive.ofMul (Units.map (algebraMap K L).toMonoidHom m)
  have hv : (lift (n • restrictPoints G (fieldPointArrow K L) R)).value = a := by
    rw [map_nsmul]
    change (n • embed (mapFieldPoints f (restrictPoints G (fieldPointArrow K L) R))).value = a
    rw [hd,← hb]
    change (embed (sec b) + embed (Additive.ofMul (unitPoint K L Unit (fun _ => a) ≫ incl))).value = a
    rw [← hi a]
    change (embed (sec b) + embed (κ.symm a).val).value = a
    unfold embed
    rw [D.sectionLift_section,D.sectionLift_kernel,D.add_value,κ.apply_symm_apply]
    change (0 : Additive Lˣ) + a + D.μ (φ b) 0 q = a
    rw [D.symm (φ b) 0,D.zero,zero_add,add_zero]
  change algebraMap L ℂ ((lift (n • restrictPoints G (fieldPointArrow K L) R)).value.toMul : L) *
    sigmaInverse S z w = c
  rw [hv]
  change algebraMap L ℂ (algebraMap K L (m : K)) * _ = _
  rw [← IsScalarTower.algebraMap_apply,center]
#print axioms rankStopSectionCenterBase
end Q484.Height




