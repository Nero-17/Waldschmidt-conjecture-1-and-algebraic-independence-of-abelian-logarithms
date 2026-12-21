import Q484.HeightFull.RankArchGroundUnit
import Q484.HeightComplex.RankArchCentralExp
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open ComplexFactor MarkedProjection Q484.Crystal
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {G G₀ B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
    [GrpObj B] [IsCommMonObj B] {I : Type} [LinearOrder I]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "F" => Over.mk (fieldSpecMap K L)
local notation "Ku" => (upperMarks (I:=I))
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

theorem rankArchGroundMilne
    {T : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (T j)] [∀ j, IsCommMonObj (T j)]
    (R : schemePoints G O) (R₀ : schemePoints G₀ O) (r : G ⟶ G₀) [IsMonHom r]
    (hr : markedGroundMap r R = R₀)
    (f : ∀ j, G₀ ⟶ T j) [∀ j, IsMonHom (f j)]
    (p : ∀ j, T j ⟶ B) [∀ j, IsMonHom (p j)]
    (incl : ∀ j, schemeTorus K Unit ⟶ T j)
    {U : ∀ i, Ku i → Over (Spec (.of K))}
    (op : ∀ i j, U i j ⟶ B) (s : ∀ i j, U i j ⟶ T (⟨(i,j.val),j.property⟩ : PairIndex I))
    (n : ℕ) (units : ∀ i, Ku i → Kˣ) (b : I → (G ⟶ B))
    (hπ : ∀ i j, s i j ≫ p (⟨(i,j.val),j.property⟩ : PairIndex I) = op i j)
    (hunit : ∀ i j, ∃ u : O ⟶ U i j, u ≫ op i j = (n • R).toMul ≫ b i ∧
      ((Additive.ofMul ((n • R).toMul ≫ (r ≫ f (⟨(i,j.val),j.property⟩ : PairIndex I))) : schemePoints (T (⟨(i,j.val),j.property⟩ : PairIndex I)) O) -
        Additive.ofMul (u ≫ s i j)).toMul = unitSections K Unit (fun _ => Additive.ofMul (units i j)) ≫ incl (⟨(i,j.val),j.property⟩ : PairIndex I))
    {A : PairIndex I → Type} [∀ j, AddCommGroup (A j)] {C : Type} [AddCommGroup C]
    (embed : ∀ j, schemePoints (T j) F →+ A j) (exp : ℂ →+ C)
    (baseC : ∀ j, A j →+ C) (ontoC : ∀ j, Function.Surjective (baseC j))
    (idC : schemePoints B F →+ C) (compat : ∀ j y, baseC j (embed j y) = idC (mapFieldPoints (p j) y))
    (ker : ∀ j (m : Additive Lˣ), mapFieldPoints (p j) (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j)) = 0)
    {Λ quasi : ℤ × ℤ →+ ℂ}
    (exactness : ∀ w, exp w = 0 ↔ ∃ a, Λ a = w)
    (span : ∀ w : ℂ, ∃ a b : ℝ, w = a * Λ (1,0) + b * Λ (0,1))
    (z t : I → ℂ) (value : ∀ j, A j → ℂ → ℂ) (unit : ∀ j, value j 0 0 = 1)
    (nz : ∀ j y w, exp w = baseC j y → value j y w ≠ 0)
    (shift : ∀ j y w, exp w = baseC j y → ∀ a,
      value j y (w + Λ a) = value j y w * Complex.exp (-(quasi a*z j.val.2)))
    (D : PairIndex I → ℂ → ℂ → ℂ) (smooth : ∀ j v, Differentiable ℂ (fun w => D j w v))
    (mulValue : ∀ j y x w v, exp w = baseC j y → exp v = baseC j x →
      value j (y+x) (w+v) = value j y w * value j x v * D j w v)
    (axis : ∀ j (m : Additive Lˣ), value j (embed j (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl j))) 0 =
      algebraMap L ℂ (m.toMul : L))
    (sigma : ℂ → ℂ)
    (formula : ∀ i j (v : O ⟶ U i j), v ≫ op i j = (n • R).toMul ≫ b i → ∀ w, exp w = idC (Additive.ofMul ((fieldPointArrow K L ≫ v) ≫ op i j)) →
      value (⟨(i,j.val),j.property⟩ : PairIndex I) (embed (⟨(i,j.val),j.property⟩ : PairIndex I) (Additive.ofMul ((fieldPointArrow K L ≫ v) ≫ s i j))) w = sigmaInverse sigma w (z j.val))
    (hz : ∀ j, exp (z j.val.1) = baseC j (embed j (mapFieldPoints (f j) (restrictPoints G₀ (fieldPointArrow K L) R₀))))
    (gamma : PairIndex I → ℂ)
    (law : ∀ j, Complex.exp (gamma j - t j.val.1 * z j.val.2) =
      value j (embed j (mapFieldPoints (f j) (restrictPoints G₀ (fieldPointArrow K L) R₀))) (z j.val.1)) :
    ∀ i : I, ∀ j : Ku i, algebraMap K ℂ (units i j : K) * sigmaInverse sigma (n • z i) (z j.val) =
      Complex.exp (centerExtend (n • gamma) (.inl i) j - (n • t i) * z j.val) := by
  refine rankArchCentralExpOfLaw sigma z t _ n units ?_ gamma law
  intro i j
  obtain ⟨u,hb,hu⟩ := hunit i j
  have eq : (n • R).toMul ≫ (r ≫ f (⟨(i,j.val),j.property⟩ : PairIndex I)) = (n • R₀).toMul ≫ f (⟨(i,j.val),j.property⟩ : PairIndex I) := by
    rw [← Category.assoc]
    have hs := (map_nsmul (markedGroundMap r) n R).trans (congrArg (n • ·) hr)
    exact congrArg (fun x => x.toMul ≫ f (⟨(i,j.val),j.property⟩ : PairIndex I)) hs
  rw [eq] at hu
  refine rankArchGroundUnit R₀ (f (⟨(i,j.val),j.property⟩ : PairIndex I)) (p _) (incl _) (s i j) n (units i j) u hu
    (embed _) exp (baseC _) (ontoC _) idC (compat _) (ker _) exactness span (z j.val)
    (value _) (unit _) (nz _) (shift ⟨(i,j.val),j.property⟩) (D _) (smooth _) (mulValue _) (axis _) sigma ?_ (z i) (hz ⟨(i,j.val),j.property⟩)
  intro w hw
  rw [hπ] at hw
  exact formula i j u hb w hw

#print axioms rankArchGroundMilne
end Q484.Height
