import Q484.HeightFull.RankArchActualCenter
import Q484.HeightFull.RankArchActualHz
open CategoryTheory.Limits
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

theorem rankArchReadyCenter (L : Type) [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {T : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (T j)] [∀ j, IsCommMonObj (T j)]
    (R : schemePoints G O) (R₀ : schemePoints G₀ O) (r : G ⟶ G₀) [IsMonHom r]
    (hr : markedGroundMap r R = R₀)
    (p : ∀ j, T j ⟶ A.variety) [∀ j, IsMonHom (p j)]
    (u₀ : G₀ ⟶ ∏ᶜ fun _ : I => A.variety) (v₀ : G₀ ⟶ ∏ᶜ T)
    (sq : IsPullback u₀ v₀ (fibreBaseArrow I A.variety) (fibreTupleArrow p))
    [∀ i, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) i)] [∀ j, IsMonHom (v₀ ≫ Pi.π T j)]
    (b : I → (G ⟶ A.variety)) [∀ i, IsMonHom (b i)]
    {H : Type} [AddCommGroup H] (φ₀ : A.points →+ H)
    {points : I → H} (ind : LinearIndependent ℤ points)
    {P : ∀ i : I, Ku i → A.points} (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (base : ∀ i, φ₀ (markedGroundMap (b i) R) = points i)
    (hb : ∀ i, φ₀ (markedGroundMap (u₀ ≫ Pi.π (fun _ : I => A.variety) i) R₀) = points i)
    (n : ℕ) (hn : 2 ≤ n)
    (m : ∀ i j, ActionMilneModel (p (pair i j)) e (restrictPoints A.variety (fieldPointArrow K ℂ) (P i j)))
    (U : ∀ i, Ku i → A.variety.left.Opens) (sec : ∀ i j, vectorOpen A (U i j) ⟶ T (pair i j))
    (units : ∀ i, Ku i → Kˣ)
    (hπ : ∀ i j, sec i j ≫ p (pair i j) = vectorOpenMap A (U i j))
    (selected : ∀ i j, U i j = (m i j).Uₐ ∧ HEq (sec i j) (actionMilneSection (m i j)))
    (hunit : ∀ i j, ∃ u : O ⟶ vectorOpen A (U i j), u ≫ vectorOpenMap A (U i j) = (n • R).toMul ≫ b i ∧
      ((Additive.ofMul ((n • R).toMul ≫ (r ≫ v₀ ≫ Pi.π T (pair i j))) : schemePoints (T (pair i j)) O) -
        Additive.ofMul (u ≫ sec i j)).toMul = unitSections K Unit (fun _ => Additive.ofMul (units i j)) ≫ (m i j).inc)
    {C : Type} [AddCommGroup C] (D : SigmaExtension C ℂ)
    (φ : A.pointsOver ℂ →+ C) (inj : Function.Injective φ)
    (κ : ∀ i j, (mapFieldPoints (L:=ℂ) (p (pair i j))).ker ≃+ Additive ℂˣ)
    (s : ∀ i j, A.pointsOver ℂ → schemePoints (T (pair i j)) X)
    (hs : ∀ i j (a : A.pointsOver ℂ), mapFieldPoints (p (pair i j)) (s i j a) = a)
    (hi : ∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ (m i j).inc)
    (hμ : ∀ i j (a b : A.pointsOver ℂ), κ i j ⟨s i j a + s i j b - s i j (a+b), by
      change mapFieldPoints (p (pair i j)) _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (restrictPoints A.variety (fieldPointArrow K ℂ) (P i j))))
    (chart : ∀ i j (a : A.pointsOver ℂ), a ≠ 0 → a ≠ restrictPoints A.variety (fieldPointArrow K ℂ) (P i j) →
      a ≠ -restrictPoints A.variety (fieldPointArrow K ℂ) (P i j) →
      ∃ v : X ⟶ vectorOpen A (m i j).Uₐ, v ≫ vectorOpenMap A (m i j).Uₐ = a.toMul ∧
        v ≫ actionMilneSection (m i j) = (s i j a).toMul)
    (S : ℂ → ℂ) (log : C → ℂ) (exp : ℂ →+ C)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (exactness : ∀ w, exp w = 0 ↔ ∃ a, Λ a = w)
    (span : ∀ w : ℂ, ∃ a b : ℝ, w = a * Λ (1,0) + b * Λ (0,1))
    (ll : ∀ a, exp (log a) = a)
    (realize : ∀ a b c, algebraMap ℂ ℂ ((D.μ a b c).toMul : ℂ) = sigmaMultiply S (log a) (log b) (log c))
    (lg : H → ℂ) (same : ∀ x, log (φ (restrictPoints A.variety (fieldPointArrow K ℂ) x)) = lg (φ₀ x))
    (t : I → ℂ) (gamma : PairIndex I → ℂ) :
    let z := fun i => lg (points i)
    let q := fun j : PairIndex I => φ (restrictPoints A.variety (fieldPointArrow K ℂ) (P j.val.1 ⟨j.val.2,j.property⟩))
    let embed := fun j : PairIndex I => rankArchValueEmbed (L:=L) D (q j) (p j)
      (κ j.val.1 ⟨j.val.2,j.property⟩) (s j.val.1 ⟨j.val.2,j.property⟩)
      (hs j.val.1 ⟨j.val.2,j.property⟩) φ (hμ j.val.1 ⟨j.val.2,j.property⟩)
    (∀ j, Complex.exp (gamma j - t j.val.1 * z j.val.2) = D.rankArchValue S log (q j)
       (embed j (mapFieldPoints (v₀ ≫ Pi.π T j) (restrictPoints G₀ (fieldPointArrow K L) R₀))) (z j.val.1)) →
    ∀ i : I, ∀ j : Ku i, algebraMap K ℂ (units i j : K) * sigmaInverse S (n • z i) (z j.val) =
      Complex.exp (centerExtend (n • gamma) (.inl i) j - (n • t i) * z j.val) := by
  intro z q embed law
  let k := fun j : PairIndex I => κ j.val.1 ⟨j.val.2,j.property⟩
  let a := fun j : PairIndex I => s j.val.1 ⟨j.val.2,j.property⟩
  let ha := fun j : PairIndex I => hs j.val.1 ⟨j.val.2,j.property⟩
  let mulLaw := fun j : PairIndex I => hμ j.val.1 ⟨j.val.2,j.property⟩
  have hq (j : PairIndex I) : log (q j) = z j.val.2 := by
    unfold q z
    rw [same,labels]
  exact rankArchActualCenter (L:=L) R R₀ r hr (fun j => v₀ ≫ Pi.π T j) p b φ₀ ind labels base n hn m U sec
    units hπ selected hunit D q φ inj k a ha hi mulLaw chart S log exp h exactness span ll realize z t hq gamma
    (rankArchActualHz (L:=L) R₀ p u₀ v₀ sq φ₀ hb D q φ k a ha mulLaw exp log lg ll same) law

#print axioms rankArchReadyCenter
end Q484.Height
