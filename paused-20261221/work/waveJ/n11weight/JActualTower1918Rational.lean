import JActualTower1859Arrow
import JActualTower1859Fiber
import JActualTower1844Kernel
namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

theorem tower1918Rational {K : Type} [Field K]
    (W P : AbelianVariety K) (a : W.variety ⟶ P.variety)
    [IsMonHom a] [Epi a] (u : P.variety ⟶ W.variety) [IsMonHom u] (n : ℕ)
    (hn : 0 < n) (h : a ≫ u = W.multiplication n)
    (milne : W.MilneFiniteFlat)
    {m : ℕ} (generators : (Fin m → ℤ) →+ P.points)
    (onto : Function.Surjective generators) :
    Finite (mapPoints W P a).ker ∧ Finite (P.points ⧸ (mapPoints W P a).range) := by
  letI : Finite {x : W.points // n • x = 0} := tower1859Fiber W milne n hn
  obtain ⟨forward,reverse⟩ := tower1859Points W P a u n h
  exact tower1844Kernel (mapPoints W P a) (mapPoints P W u) n hn forward reverse generators onto

#print axioms tower1918Rational
end Q484.Curve
