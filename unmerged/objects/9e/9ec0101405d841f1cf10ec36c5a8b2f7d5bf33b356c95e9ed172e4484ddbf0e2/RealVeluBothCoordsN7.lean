import Q484.Crystal.RealVeluBothDegreeN7
import Q484.Crystal.RealVeluCoordsPullN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 6000000

theorem firstDeuringRealVeluBothCoordsN7 {k : Type} [Field k] [DecidableEq k]
    [Infinite k] [IsAlgClosed k] [CharP k 3] [PerfectRing k 3]
    (U : WeierstrassCurve k) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : k) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve k) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) (label : Fin 4)
    [DecidableEq (spec z).toAffine.FunctionField] [DecidableEq U.toAffine.FunctionField]
    (count : TraceTorsionCount.{0} 3) (mul : TraceMultiplyDegree 3 U.toAffine)
    (specialLaw : TraceGenericFiber k)
    {K G : Type} [Field K] [DecidableEq K] [AddCommGroup G] [Infinite K] [IsAlgClosed K] [CharZero K]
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
    (wide : ∀ z, exp z ∈ H.map ι ↔ z ∈ L'.lattice)
    (r : H → ℂ) (hr : ∀ h, exp (r h) = ι h.val)
    (e : H × L.lattice ≃ L'.lattice) (he : ∀ h w, (e (h,w)).val = w.val - r h)
    (exp' : ℂ →+ (W.map j).Point) (ker' : ∀ z, exp' z = 0 ↔ z ∈ L'.lattice)
    (ρ : W.Point →+ (W.map j).Point) (hρ : Function.Injective ρ)
    (embed : ∀ x y h, ρ (.some x y h) =
      .some (j x) (j y) ((W.map_nonsingular j.injective x y).mpr h))
    (uniform : ∀ z : ℂ, z ∉ L'.lattice →
      ∃ h, exp' z = .some (℘[L'] z - a₂/3) (℘'[L'] z / 2) h) 
    (red : E.Point →+ (spec z).toAffine.Point)
    (good : ∃ e : killedBy 4900 E.Point ≃+ killedBy 4900 (spec z).toAffine.Point,
      ∀ x, (e x).val = red x.val) :
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ) label
    let src := (specialN7Identify (show spec z = spec z from rfl)).trans (specialN7Pick spec U hu ss z)
    let φ := β.comp src.toAddMonoidHom
    (∀ x, x ∈ H ↔ 4900 • x = 0 ∧ β (src (red x)) = 0) →
    ∃ ψ : E.Point →+ W.Point, ψ.ker = H ∧
      (∀ P, P ∉ H →
        affineCoords W (ψ P) false =
          (∑ h : H, affineCoords E (P+h.val) false) -
            ∑ h ∈ Finset.univ.erase (0:H), affineCoords E h.val false ∧
        affineCoords W (ψ P) true = ∑ h : H, affineCoords E (P+h.val) true) ∧
      (∀ P z, exp z = ι P → exp' z = ρ (ψ P)) ∧
      ∃ p : W.FunctionField →ₐ[K] E.FunctionField, tracePullEval A ψ p ∧
        p (traceGenericX W) = (∑ h : H, A.τ h.val (traceGenericX E)) -
          algebraMap K E.FunctionField (∑ h ∈ Finset.univ.erase (0:H), affineCoords E h.val false) ∧
        p (traceGenericY W) = ∑ h : H, A.τ h.val (traceGenericY E) ∧
    ∃ (Aspec : TraceAtlas (spec z).toAffine) (C : TraceAtlas U.toAffine)
      (pull : U.toAffine.FunctionField →ₐ[k] (spec z).toAffine.FunctionField),
      tracePullEval Aspec φ pull ∧
      (letI := pull.toRingHom.toAlgebra
       Module.finrank U.toAffine.FunctionField (spec z).toAffine.FunctionField =
         firstDenominator label ^ 2) ∧
    Finite φ.ker ∧ Nat.card φ.ker = firstDenominator label ^ 2 ∧
    Nat.card H = firstDenominator label ^ 2 ∧
    (letI := p.toRingHom.toAlgebra
     Module.finrank W.FunctionField E.FunctionField = firstDenominator label ^ 2) ∧
    ∃ a b c d e : k, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      ∀ P : (spec z).toAffine.Point, φ P ≠ 0 →
      (∑ i : H, affineCoords (spec z).toAffine (P + red i.val) false) =
        a * affineCoords U.toAffine (φ P) false + b ∧
      (∑ i : H, affineCoords (spec z).toAffine (P + red i.val) true) =
        c * affineCoords U.toAffine (φ P) true + d * affineCoords U.toAffine (φ P) false + e := by
  intro ζ J β src φ hH
  obtain ⟨ψ,hk,coords,comm,p,ev,hx,hy⟩ :=
    firstRealVeluCoordsPullN7 j E W A B a₂ L L' exp sur ker ι inj coord H wide r hr e he
      exp' ker' ρ hρ embed uniform
  exact ⟨ψ,hk,coords,comm,p,ev,hx,hy,
    firstDeuringRealVeluBothDegreeN7 U hu a ha spec ss z label count mul specialLaw
      law E W A ψ p ev red H hk good hH⟩

#print axioms firstDeuringRealVeluBothCoordsN7
end Q484.Crystal.NeroFirstCopy
