import Q484.HeightFull.OrbitCoverCenterLines
import Q484.CrystalFull.JetLabelLift
import Q484.HeightFull.GridModelMatch
import Q484.HeightFull.MarkedUnitPointSlope
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightDisk Q484.HeightFull Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
variable {K I : Type} [Field K] [CharZero K] [DecidableEq K]
    (D : WeierstrassCurve.Affine K) (f : K →+* ℂ) (Λ : PeriodPair)
    {S : ℂ → ℂ} (u : ℂ →+ (D.map f).Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = Point.some (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (zeroes : ∀ w, S w = 0 → u w = 0) (onto : Function.Surjective u)
include aff zeroes onto

theorem chosenTowerLocalArch (Q : D.Point) (hn : Q ≠ 0) :
    ∃ z, S z ≠ 0 ∧ f (markedX Q) = Λ.weierstrassP z ∧ f (markedY Q) = Λ.derivWeierstrassP z := by
  letI : Algebra K ℂ := f.toAlgebra
  let r : D.Point →+ (D.map f).Point := Point.map (W' := D) (Algebra.ofId K ℂ)
  have inj : Function.Injective r := Point.map_injective (W' := D) (Algebra.ofId K ℂ)
  obtain ⟨z,hz⟩ := onto (r Q)
  have hs : S z ≠ 0 := fun h => hn (inj
    (hz.symm.trans ((zeroes z h).trans (map_zero r).symm)))
  obtain ⟨_,he⟩ := aff z hs
  refine ⟨z,hs,?_⟩
  cases Q with
  | zero => exact (hn rfl).elim
  | some x y h =>
    obtain ⟨hx,hy⟩ := Point.some.inj (hz.symm.trans he)
    change f x = _ ∧ f (2*y) = _
    change f y = _ at hy
    refine ⟨hx,?_⟩
    rw [map_mul,map_ofNat,hy]
    ring

theorem chosenTowerLocalArchOrbit (Q : I → D.Point) (hn : ∀ i, Q i ≠ 0)
    (values : I → Fin 3 → K) (hx : ∀ i, values i 0 = markedX (Q i))
    (hy : ∀ i, values i 1 = markedY (Q i)) :
    ∀ i, ∃ z, S z ≠ 0 ∧ f (values i 0) = Λ.weierstrassP z ∧
      f (values i 1) = Λ.derivWeierstrassP z := by
  intro i
  rw [hx,hy]
  exact chosenTowerLocalArch D f Λ u aff zeroes onto _ (hn i)

theorem chosenTowerLocalArchTorsion [D.IsElliptic] (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -E.c₄/48) (h6 : D.a₆ = -E.c₆/864)
    {N : ℕ} (P : I → D.Point) (kill : ∀ i, N • P i = 0) (nz : ∀ i, P i ≠ 0)
    (coord : D.Point → Fin 3 → K)
    (ex : ∀ i, coord (P i) 1 = affineCoords E (jetLabelPoint (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)) (P i)) false + E.b₂/12)
    (ey : ∀ i, coord (P i) 2 = 2*affineCoords E (jetLabelPoint (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)) (P i)) true +
      E.a₁*affineCoords E (jetLabelPoint (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)) (P i)) false + E.a₃) :
    ∀ i, ∃ z, S z ≠ 0 ∧ f (coord (P i) 1) = Λ.weierstrassP z ∧
      f (coord (P i) 2) = Λ.derivWeierstrassP z := by
  intro i
  have xy : coord (P i) 1 = markedX (P i) ∧ coord (P i) 2 = markedY (P i) := by
    have hv : jetLabelPoint (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6)) (P i) =
        (gridModelEquiv E D h1 h2 h3 h4 h6).symm (P i) := jetLabelPoint_val _ _ (kill i)
    rw [ex,ey,hv]
    cases ht : P i with
    | zero => exact (nz i ht).elim
    | some x y h =>
      change x-E.b₂/12+E.b₂/12 = x ∧
        2*(y-(E.a₁*(x-E.b₂/12)+E.a₃)/2)+E.a₁*(x-E.b₂/12)+E.a₃ = 2*y
      constructor <;> ring
  rw [xy.1,xy.2]
  exact chosenTowerLocalArch D f Λ u aff zeroes onto _ (nz i)

#print axioms chosenTowerLocalArchOrbit
#print axioms chosenTowerLocalArchTorsion
end Q484.Signed.Direct
