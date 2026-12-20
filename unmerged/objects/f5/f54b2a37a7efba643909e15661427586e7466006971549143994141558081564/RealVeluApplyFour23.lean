import Q484.Crystal.RealVeluFourCorrection23
import Q484.Crystal.RealVeluBothCoordsN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve.Affine
open scoped PeriodPair
set_option maxHeartbeats 6000000

theorem firstDeuringRealVeluApplyFour23 {k : Type} [Field k] [DecidableEq k]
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
    {F : Type} [Field F] [Algebra F K]
    (family : Fin 4 → AddSubgroup E.Point) [∀ i, Fintype (family i)]
    [∀ i, DecidableEq (family i)] (S : Fin 4 → F)
    (corr : ∀ i, (∑ x ∈ Finset.univ.erase (0 : family i), affineCoords E x.val false) =
      algebraMap F K (S i))

    (wide : ∀ z, exp z ∈ (family label).map ι ↔ z ∈ L'.lattice)
    (r : (family label) → ℂ) (hr : ∀ h, exp (r h) = ι h.val)
    (e : (family label) × L.lattice ≃ L'.lattice) (he : ∀ h w, (e (h,w)).val = w.val - r h)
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
    (∀ i x, x ∈ family i ↔ 4900 • x = 0 ∧ firstPeriodPointMaps J (firstPeriodPointW ζ) i (src (red x)) = 0) →
    ∃ ψ : E.Point →+ W.Point, ψ.ker = (family label) ∧
      (∀ P, ψ P ≠ 0 →
        affineCoords W (ψ P) false =
          (∑ h : (family label), affineCoords E (P+h.val) false) -
            algebraMap F K (S label) ∧
        affineCoords W (ψ P) true = ∑ h : (family label), affineCoords E (P+h.val) true) ∧
      (∀ P z, exp z = ι P → exp' z = ρ (ψ P)) ∧
      ∃ p : W.FunctionField →ₐ[K] E.FunctionField, tracePullEval A ψ p ∧
        p (traceGenericX W) = (∑ h : (family label), A.τ h.val (traceGenericX E)) -
          algebraMap K E.FunctionField (algebraMap F K (S label)) ∧
        p (traceGenericY W) = ∑ h : (family label), A.τ h.val (traceGenericY E) ∧
    ∃ (Aspec : TraceAtlas (spec z).toAffine) (C : TraceAtlas U.toAffine)
      (pull : U.toAffine.FunctionField →ₐ[k] (spec z).toAffine.FunctionField),
      tracePullEval Aspec φ pull ∧
      (letI := pull.toRingHom.toAlgebra
       Module.finrank U.toAffine.FunctionField (spec z).toAffine.FunctionField =
         firstDenominator label ^ 2) ∧
    Finite φ.ker ∧ Nat.card φ.ker = firstDenominator label ^ 2 ∧
    Nat.card (family label) = firstDenominator label ^ 2 ∧
    (letI := p.toRingHom.toAlgebra
     Module.finrank W.FunctionField E.FunctionField = firstDenominator label ^ 2) ∧
    ∃ a b c d e : k, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      ∀ P : (spec z).toAffine.Point, φ P ≠ 0 →
      (∑ i : (family label), affineCoords (spec z).toAffine (P + red i.val) false) =
        a * affineCoords U.toAffine (φ P) false + b ∧
      (∑ i : (family label), affineCoords (spec z).toAffine (P + red i.val) true) =
        c * affineCoords U.toAffine (φ P) true + d * affineCoords U.toAffine (φ P) false + e := by
  intro ζ J β src φ hH
  obtain ⟨ψ,hk,coords,comm,p,ev,hx,hy,rest⟩ :=
    firstDeuringRealVeluBothCoordsN7 U hu a ha spec ss z label count mul specialLaw
      law j E W A B a₂ L L' exp sur ker ι inj coord (family label) wide r hr e he
      exp' ker' ρ hρ embed uniform red good (hH label)
  refine ⟨ψ,hk,?_,comm,p,ev,?_,hy,rest⟩
  · intro P hp
    have out : P ∉ family label := by
      rw [← hk]
      exact hp
    rw [← corr label]
    exact coords P out
  · rw [← corr label]
    exact hx

#print axioms firstDeuringRealVeluApplyFour23
end Q484.Crystal.NeroFirstCopy