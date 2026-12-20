import Q484.Crystal.RealVeluCoordsPullN7
import Q484.Crystal.RealVeluDegreeAtN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.Height Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 3500000

theorem firstRealVeluCoordsDegreeN7 {K G : Type} [Field K] [DecidableEq K] [AddCommGroup G] [Infinite K] [IsAlgClosed K] [CharZero K]
    (law : TraceGenericFiber K)
    (j : K →+* ℂ) (E W : WeierstrassCurve.Affine K) [E.IsElliptic] [W.IsElliptic]
    [DecidableEq E.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas E) (B : TraceAtlas W)
    [(W.map j).IsElliptic] (a₂ : ℂ)
    (L L' : PeriodPair) (exp : ℂ →+ G) (sur : Function.Surjective exp)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (ι : E.Point →+ G) (inj : Function.Injective ι)
    (coord : ∀ P : E.Point, P ≠ 0 → ∀ z : ℂ, exp z = ι P →
      j (affineCoords E P false) = ℘[L] z - a₂/3 ∧ j (affineCoords E P true) = ℘'[L] z / 2)
    (H : AddSubgroup E.Point) [Fintype H] [DecidableEq H]
    (label : Fin 4) (card : Nat.card H = firstDenominator label ^ 2)
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val)
    (e : H × L.lattice ≃ L'.lattice) (he : ∀ h w, (e (h,w)).val = w.val - r h)
    (exp' : ℂ →+ (W.map j).Point) (ker' : ∀ z, exp' z = 0 ↔ z ∈ L'.lattice)
    (ρ : W.Point →+ (W.map j).Point) (hρ : Function.Injective ρ)
    (embed : ∀ x y h, ρ (.some x y h) =
      .some (j x) (j y) ((W.map_nonsingular j.injective x y).mpr h))
    (uniform : ∀ z : ℂ, z ∉ L'.lattice →
      ∃ h, exp' z = .some (℘[L'] z - a₂/3) (℘'[L'] z / 2) h) :
    ∃ φ : E.Point →+ W.Point, φ.ker = H ∧
      (∀ P, P ∉ H →
        affineCoords W (φ P) false =
          (∑ h : H, affineCoords E (P+h.val) false) -
            ∑ h ∈ Finset.univ.erase (0:H), affineCoords E h.val false ∧
        affineCoords W (φ P) true = ∑ h : H, affineCoords E (P+h.val) true) ∧
      (∀ P z, exp z = ι P → exp' z = ρ (φ P)) ∧
      ∃ pull : W.FunctionField →ₐ[K] E.FunctionField, tracePullEval A φ pull ∧
        pull (traceGenericX W) = (∑ h : H, A.τ h.val (traceGenericX E)) -
          algebraMap K E.FunctionField (∑ h ∈ Finset.univ.erase (0:H), affineCoords E h.val false) ∧
        pull (traceGenericY W) = ∑ h : H, A.τ h.val (traceGenericY E) ∧
        (letI := pull.toRingHom.toAlgebra
         Module.finrank W.FunctionField E.FunctionField = firstDenominator label ^ 2) := by
  obtain ⟨φ,hk,coords,comm,pull,ev,hx,hy⟩ :=
    firstRealVeluCoordsPullN7 j E W A B a₂ L L' exp sur ker ι inj coord H wide r hr e he
      exp' ker' ρ hρ embed uniform
  exact ⟨φ,hk,coords,comm,pull,ev,hx,hy,
    firstDeuringRealVeluDegreeAtN7 law A φ label H hk card pull ev⟩

#print axioms firstRealVeluCoordsDegreeN7
end Q484.Crystal.NeroFirstCopy
