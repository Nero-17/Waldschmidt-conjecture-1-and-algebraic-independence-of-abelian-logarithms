import Q484.HeightFull.RankArchMilneFormula
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1600000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T] {A : AbelianVariety K}
    {C : Type} [AddCommGroup C] (D : SigmaExtension C ℂ) (q : C)
    (π : T ⟶ A.variety) [IsMonHom π]
    (κ : ((mapFieldPoints (L:=ℂ) π)).ker ≃+ Additive ℂˣ)
    (s : schemePoints A.variety (Over.mk (fieldSpecMap K ℂ)) → schemePoints T (Over.mk (fieldSpecMap K ℂ))) (hs : ∀ a : schemePoints A.variety (Over.mk (fieldSpecMap K ℂ)), (mapFieldPoints (L:=ℂ) π) (s a) = a)
    (φ : schemePoints A.variety (Over.mk (fieldSpecMap K ℂ)) →+ C)
    (hμ : ∀ a b : schemePoints A.variety (Over.mk (fieldSpecMap K ℂ)), κ ⟨s a + s b - s (a+b), by
      change (mapFieldPoints (L:=ℂ) π) _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q)


open Q484.AddSection Q484.AddChange Q484.Local Q484.Projection.ProjectiveChart
local notation "X" => Over.mk (fieldSpecMap K ℂ)
local notation "Y" => Over.mk (fieldSpecMap K L)
variable [GrpObj (Q484.Mixed.schemeTorus K Unit)] {e : A.variety.left ⟶ space (Fin 3) K}


open ComplexFactor
variable {I H : Type} [LinearOrder I] [Fintype I] [AddCommGroup H]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]

include hμ in
theorem rankArchMilneGround (L : Type) [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (b : I → (G ⟶ A.variety)) [∀ i, IsMonHom (b i)]
    (φ₀ : A.points →+ H) {points : I → H} (ind : LinearIndependent ℤ points)
    {P : ∀ i : I, upperMarks i → A.points}
    (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (base : ∀ i, φ₀ (markedGroundMap (b i) R) = points i)
    (n : ℕ) (hn : 2 ≤ n) (i : I) (j : upperMarks i)
    (m : ActionMilneModel π e (restrictPoints A.variety (fieldPointArrow K ℂ) (P i j)))
    (U : A.variety.left.Opens) (sec : vectorOpen A U ⟶ T)
    (selected : U = m.Uₐ ∧ HEq sec (actionMilneSection m))
    (chart : ∀ a : A.pointsOver ℂ, a ≠ 0 → a ≠ restrictPoints A.variety (fieldPointArrow K ℂ) (P i j) →
      a ≠ -restrictPoints A.variety (fieldPointArrow K ℂ) (P i j) →
      ∃ v : X ⟶ vectorOpen A m.Uₐ, v ≫ vectorOpenMap A m.Uₐ = a.toMul ∧
        v ≫ actionMilneSection m = (s a).toMul)
    (S : ℂ → ℂ) (log : C → ℂ) (z : I → ℂ) (hq : log q = z j.val)
    (v : Over.mk (𝟙 (Spec (.of K))) ⟶ vectorOpen A U)
    (hv : v ≫ vectorOpenMap A U = (n • R).toMul ≫ b i) (w : ℂ) :
    D.rankArchValue S log q (rankArchValueEmbed D q π κ s hs φ hμ
      (Additive.ofMul ((fieldPointArrow K L ≫ v) ≫ sec))) w = sigmaInverse S w (z j.val) := by
  obtain ⟨h₀,h₁,h₂⟩ := rankArchGroundAvoid L R b φ₀ ind labels base n hn i j (vectorOpenMap A U) v hv
  rw [← hq]
  exact rankArchMilneFormula D q π κ s hs φ hμ m U sec selected chart S log (fieldPointArrow K L ≫ v) w h₀ h₁ h₂

#print axioms rankArchMilneGround
end Q484.Height
