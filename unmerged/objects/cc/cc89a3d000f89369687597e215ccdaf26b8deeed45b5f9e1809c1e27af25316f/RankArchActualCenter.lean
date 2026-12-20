import Q484.HeightFull.RankArchGroundMilne
import Q484.HeightFull.RankArchMilneGround
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open ComplexFactor MarkedProjection Q484.Crystal
open Q484.AddSection Q484.AddChange Q484.Local Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {G G₀ : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
    {A : AbelianVariety K} {I : Type} [LinearOrder I] [Fintype I]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)] {e : A.variety.left ⟶ space (Fin 3) K}
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "X" => Over.mk (fieldSpecMap K ℂ)
local notation "F" => Over.mk (fieldSpecMap K L)
local notation "Ku" => (upperMarks (I:=I))
set_option quotPrecheck false
local notation "pair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))

theorem rankArchActualCenter
    {T : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (T j)] [∀ j, IsCommMonObj (T j)]
    (R : schemePoints G O) (R₀ : schemePoints G₀ O) (r : G ⟶ G₀) [IsMonHom r]
    (hr : markedGroundMap r R = R₀)
    (f : ∀ j, G₀ ⟶ T j) [∀ j, IsMonHom (f j)]
    (p : ∀ j, T j ⟶ A.variety) [∀ j, IsMonHom (p j)]
    (b : I → (G ⟶ A.variety)) [∀ i, IsMonHom (b i)]
    {H : Type} [AddCommGroup H] (φ₀ : A.points →+ H)
    {points : I → H} (ind : LinearIndependent ℤ points)
    {P : ∀ i : I, Ku i → A.points} (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (base : ∀ i, φ₀ (markedGroundMap (b i) R) = points i)
    (n : ℕ) (hn : 2 ≤ n)
    (m : ∀ i j, ActionMilneModel (p (pair i j)) e (restrictPoints A.variety (fieldPointArrow K ℂ) (P i j)))
    (U : ∀ i, Ku i → A.variety.left.Opens) (sec : ∀ i j, vectorOpen A (U i j) ⟶ T (pair i j))
    (units : ∀ i, Ku i → Kˣ)
    (hπ : ∀ i j, sec i j ≫ p (pair i j) = vectorOpenMap A (U i j))
    (selected : ∀ i j, U i j = (m i j).Uₐ ∧ HEq (sec i j) (actionMilneSection (m i j)))
    (hunit : ∀ i j, ∃ u : O ⟶ vectorOpen A (U i j), u ≫ vectorOpenMap A (U i j) = (n • R).toMul ≫ b i ∧
      ((Additive.ofMul ((n • R).toMul ≫ (r ≫ f (pair i j))) : schemePoints (T (pair i j)) O) -
        Additive.ofMul (u ≫ sec i j)).toMul = unitSections K Unit (fun _ => Additive.ofMul (units i j)) ≫ (m i j).inc)
    {C : Type} [AddCommGroup C] (D : SigmaExtension C ℂ) (q : PairIndex I → C)
    (φ : A.pointsOver ℂ →+ C) (inj : Function.Injective φ)
    (κ : ∀ j, (mapFieldPoints (L:=ℂ) (p j)).ker ≃+ Additive ℂˣ)
    (s : ∀ j, A.pointsOver ℂ → schemePoints (T j) X)
    (hs : ∀ j (a : A.pointsOver ℂ), mapFieldPoints (p j) (s j a) = a)
    (hi : ∀ i j a, ((κ (pair i j)).symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ (m i j).inc)
    (hμ : ∀ j (a b : A.pointsOver ℂ), κ j ⟨s j a + s j b - s j (a+b), by
      change mapFieldPoints (p j) _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (q j))
    (chart : ∀ i j (a : A.pointsOver ℂ), a ≠ 0 → a ≠ restrictPoints A.variety (fieldPointArrow K ℂ) (P i j) →
      a ≠ -restrictPoints A.variety (fieldPointArrow K ℂ) (P i j) →
      ∃ v : X ⟶ vectorOpen A (m i j).Uₐ, v ≫ vectorOpenMap A (m i j).Uₐ = a.toMul ∧
        v ≫ actionMilneSection (m i j) = (s (pair i j) a).toMul)
    (S : ℂ → ℂ) (log : C → ℂ) (exp : ℂ →+ C)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ w, exp w = 0 ↔ ∃ a, Λ a = w)
    (span : ∀ w : ℂ, ∃ a b : ℝ, w = a * Λ (1,0) + b * Λ (0,1))
    (ll : ∀ a, exp (log a) = a)
    (realize : ∀ a b c, algebraMap ℂ ℂ ((D.μ a b c).toMul : ℂ) = sigmaMultiply S (log a) (log b) (log c))
    (z t : I → ℂ) (hq : ∀ j, log (q j) = z j.val.2) (gamma : PairIndex I → ℂ) :
    let embed := fun j => rankArchValueEmbed (L:=L) D (q j) (p j) (κ j) (s j) (hs j) φ (hμ j)
    let y := fun j => embed j (mapFieldPoints (f j) (restrictPoints G₀ (fieldPointArrow K L) R₀))
    (∀ j, exp (z j.val.1) = D.projection (q j) (y j)) →
    (∀ j, Complex.exp (gamma j - t j.val.1 * z j.val.2) = D.rankArchValue S log (q j) (y j) (z j.val.1)) →
    ∀ i : I, ∀ j : Ku i, algebraMap K ℂ (units i j : K) * sigmaInverse S (n • z i) (z j.val) =
      Complex.exp (centerExtend (n • gamma) (.inl i) j - (n • t i) * z j.val) := by
  intro embed y hz law
  let inc := fun j : PairIndex I => (m j.val.1 ⟨j.val.2,j.property⟩).inc
  have hk (j : PairIndex I) (a) : ((κ j).symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ inc j :=
    hi j.val.1 ⟨j.val.2,j.property⟩ a
  refine rankArchGroundMilne R R₀ r hr f p inc (fun i j => vectorOpenMap A (U i j)) sec n units b hπ hunit
    embed exp (fun j => D.projection (q j)) (fun j => rankArchValueOnto D (q j))
    (φ.comp (restrictPoints A.variety (fieldTowerArrow K L ℂ)))
    (fun j => rankArchValueEmbed_base D (q j) (p j) (κ j) (s j) (hs j) φ (hμ j))
    (fun j => rankArchValueEmbed_ker D (q j) (p j) (κ j) (s j) (hs j) φ (hμ j) (inc j) (hk j) inj)
    (quasi:=quasi) exactness span z t (fun j => D.rankArchValue S log (q j))
    (fun j => D.rankArchValue_unit S log (q j) h)
    (fun j x w _ => D.rankArchValue_nz S log (q j) h x w) ?_
    (fun _ _ _ => 1) (fun _ _ => differentiable_const _) ?_ ?_ S ?_ hz gamma law
  · intro j x w _ a
    rw [D.rankArchValue_shift S log (q j) h,hq]
  · intro j x y' w v hx hy
    exact D.rankArchValue_mul S log (q j) h (AddMonoidHom.id C) exp exactness ll realize x y' w v hx hy
  · intro j a
    unfold embed
    rw [rankArchValueEmbed_kernel D (q j) (p j) (κ j) (s j) (hs j) φ (hμ j) (inc j) (hk j)]
    simpa using D.rankArchValue_axis S log (q j) h
      (Additive.ofMul (Units.map (algebraMap L ℂ).toMonoidHom a.toMul))
  · intro i j v hv w _
    exact rankArchMilneGround D (q (pair i j)) (p _) (κ _) (s _) (hs _) φ (hμ _) L R b φ₀ ind labels base n hn i j
      (m i j) (U i j) (sec i j) (selected i j) (chart i j) S log z (hq (pair i j)) v hv w

#print axioms rankArchActualCenter
end Q484.Height
