import Q484.HeightFull.RankArchChosenCover
import Q484.HeightFull.RankArchChosenValue
import Q484.HeightFull.RankArchMilneFormula
import Q484.HeightFull.RankArchValueEmbed
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj Classical
open Q484.AddSection Q484.AddChange Q484.Local Q484.Projection.ProjectiveChart
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {C : AbelianVariety K} {J A B B' : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup B']
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    {e : C.variety.left ⟶ space (Fin 3) K}
    {T : J → Over (Spec (.of K))} [∀ j, GrpObj (T j)] [∀ j, IsCommMonObj (T j)]
local notation "X" => Over.mk (fieldSpecMap K ℂ)
local notation "Y" => Over.mk (fieldSpecMap K L)

theorem rankArchChosenCplx (p : ∀ j, T j ⟶ C.variety) [∀ j, IsMonHom (p j)]
    (r : J → C.pointsOver ℂ) (m : ∀ j, ActionMilneModel (p j) e (r j))
    (identify : C.pointsOver L ≃+ A) (embL : A → B')
    (φ : C.pointsOver ℂ →+ B) (ψ : B ≃+ B')
    (compat : ∀ x, ψ (φ (restrictPoints C.variety (fieldTowerArrow K L ℂ) x)) = embL (identify x))
    (D : SigmaExtension B ℂ) (S : ℂ → ℂ) (logF : B → ℂ)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exp : ℂ →+ B') (exactness : ∀ z, exp z = 0 ↔ ∃ a, Λ a = z)
    (law : ∀ a, exp (logF a) = ψ a)
    (realize : ∀ a b c, algebraMap ℂ ℂ ((D.μ a b c).toMul : ℂ) =
      sigmaMultiply S (logF a) (logF b) (logF c))
    (z : J → ℂ) (hz : ∀ j, logF (φ (r j)) = z j)
    (κ : ∀ j, (mapFieldPoints (L:=ℂ) (p j)).ker ≃+ Additive ℂˣ)
    (s : ∀ j, C.pointsOver ℂ → schemePoints (T j) X)
    (hs : ∀ j a, mapFieldPoints (L:=ℂ) (p j) (s j a) = a)
    (hi : ∀ j a, ((κ j).symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ (m j).inc)
    (hμ : ∀ j a b, κ j ⟨s j a + s j b - s j (a+b), by
      change mapFieldPoints (L:=ℂ) (p j) _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (r j)))
    (chart : ∀ j b, b ≠ 0 → b ≠ r j → b ≠ -r j →
      ∃ v : X ⟶ vectorOpen C (m j).Uₐ, v ≫ vectorOpenMap C (m j).Uₐ = b.toMul ∧
        v ≫ actionMilneSection (m j) = (s j b).toMul) :
    let q := fun j => φ (r j)
    let embed := fun j => rankArchValueEmbed (L:=L) D (q j) (p j) (κ j) (s j) (hs j) φ (hμ j)
    let baseC := fun j => ψ.toAddMonoidHom.comp (D.projection (q j))
    let value := fun j => D.rankArchValue S logF (q j)
    let bad := fun j => rankArchChosenBad identify (r j)
    (∀ j, Function.Surjective (baseC j)) ∧
    (∀ j y, baseC j (embed j y) = embL (identify (mapFieldPoints (p j) y))) ∧
    (∀ j, value j 0 0 = 1) ∧
    (∀ j y w, exp w = baseC j y → value j y w ≠ 0) ∧
    (∀ j y w, exp w = baseC j y →
      ∀ a, value j y (w + Λ a) = value j y w * Complex.exp (-(quasi a * z j))) ∧
    (∀ j (a : Additive Lˣ), value j (embed j (Additive.ofMul (unitPoint K L Unit (fun _ => a) ≫ (m j).inc))) 0 =
      algebraMap L ℂ (a.toMul : L)) ∧
    (∀ (_ : J) (_ : ℂ), Differentiable ℂ (fun _ : ℂ => (1 : ℂ))) ∧
    (∀ j y x v w, exp v = baseC j y → exp w = baseC j x →
      value j (y+x) (v+w) = value j y v * value j x w * 1) ∧
    (∀ j, (bad j).Finite) ∧
    (∀ j a, a ∉ bad j → ∃ u : Y ⟶ vectorOpen C (m j).Uₐ,
      identify (Additive.ofMul (u ≫ vectorOpenMap C (m j).Uₐ)) = a) ∧
    ∀ j (u : Y ⟶ vectorOpen C (m j).Uₐ) w,
      identify (Additive.ofMul (u ≫ vectorOpenMap C (m j).Uₐ)) ∉ bad j →
      exp w = embL (identify (Additive.ofMul (u ≫ vectorOpenMap C (m j).Uₐ))) →
      value j (embed j (Additive.ofMul (u ≫ actionMilneSection (m j)))) w = sigmaInverse S w (z j) := by
  intro q embed baseC value bad
  obtain ⟨onto,unit,nz,shift,smooth,mul⟩ := D.rankArchChosenValue S logF q h ψ exp exactness law realize
  refine ⟨onto,?_,unit,nz,?_,?_,smooth,mul,fun j => rankArchChosenFin identify (r j),
    fun j => rankArchChosenCover identify (m j),?_⟩
  · intro j y
    exact (congrArg ψ (rankArchValueEmbed_base D (q j) (p j) (κ j) (s j) (hs j) φ (hμ j) y)).trans (compat _)
  · intro j y w hw a
    rw [← hz j]
    exact shift j y w hw a
  · intro j a
    dsimp only [value,embed]
    rw [rankArchValueEmbed_kernel D (q j) (p j) (κ j) (s j) (hs j) φ (hμ j) (m j).inc (hi j)]
    unfold SigmaExtension.rankArchValue
    rw [h.axis,mul_one]
    rfl
  · intro j u w ha _
    have hn := rankArchChosenAvoid identify (r j) _ ha
    rw [identify.symm_apply_apply] at hn
    rw [← hz j]
    exact rankArchMilneFormula D (q j) (p j) (κ j) (s j) (hs j) φ (hμ j) (m j)
      (m j).Uₐ (actionMilneSection (m j)) ⟨rfl,HEq.rfl⟩ (chart j) S logF u w hn.1 hn.2.1 hn.2.2

#print axioms rankArchChosenCplx
end Q484.HeightFull
