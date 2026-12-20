import Q484.MixedSlots.FirstPeriodVeluDescentPull
import Q484.MixedSlots.FirstPeriodVeluParameter

namespace Q484.MixedSlots
open Q484.Height Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
set_option maxHeartbeats 1800000

theorem firstPeriodVeluDescentParameter {R K k : Type} [CommRing R] [Field K] [Field k]
    [DecidableEq K] [DecidableEq k] (i : R →+* K) (π : R →+* k)
    (E W : WeierstrassCurve K) [E.IsElliptic] [W.IsElliptic]
    (D T : WeierstrassCurve k) [D.IsElliptic] [T.IsElliptic]
    (r : E.toAffine.Point →+ D.toAffine.Point) (s : W.toAffine.Point →+ T.toAffine.Point)
    (hr : TracePointResidue i π E D r) (hs : TracePointResidue i π W T s)
    (sur : Function.Surjective r) (H : AddSubgroup E.toAffine.Point) [Fintype H] [DecidableEq H]
    (bound : H ≤ killedBy 4900 E.toAffine.Point)
    (good : ∃ e : killedBy 4900 E.toAffine.Point ≃+ killedBy 4900 D.toAffine.Point,
      ∀ x, (e x).val = r x.val)
    (φ : E.toAffine.Point →+ W.toAffine.Point) (hk : φ.ker = H)
    (coords : ∀ P, P ∉ H →
      affineCoords W.toAffine (φ P) false =
        (∑ h : H, affineCoords E.toAffine (P+h.val) false) -
          ∑ h ∈ Finset.univ.erase (0:H), affineCoords E.toAffine h.val false ∧
      affineCoords W.toAffine (φ P) true = ∑ h : H, affineCoords E.toAffine (P+h.val) true)
    [Infinite D.toAffine.Point]
    [Infinite k] [IsAlgClosed k] [DecidableEq D.toAffine.FunctionField]
    [DecidableEq T.toAffine.FunctionField]
    (A : TraceAtlas D.toAffine) (B : TraceAtlas T.toAffine) :
    let C := ∑ h ∈ Finset.univ.erase (0:H), affineCoords D.toAffine (r h.val) false
    ∃ (q : D.toAffine.Point →+ T.toAffine.Point), ∃ p : T.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField,
      (∀ P, q (r P) = s (φ P)) ∧ q.ker = H.map r ∧
      Finite q.ker ∧ Nat.card q.ker = Nat.card H ∧ tracePullEval A q p ∧
      p (traceGenericX T.toAffine) =
        (∑ h : H, A.τ (r h.val) (traceGenericX D.toAffine)) -
          algebraMap k D.toAffine.FunctionField C ∧
      p (traceGenericY T.toAffine) =
        ∑ h : H, A.τ (r h.val) (traceGenericY D.toAffine) ∧
      (A.F 0 (p (traceGenericX T.toAffine))).order = -2 ∧
      (A.F 0 (p (traceGenericY T.toAffine))).order = -3 ∧
      (A.F 0 (p (-traceGenericX T.toAffine / traceGenericY T.toAffine))).order = 1 ∧
      (A.F 0 (p (1 / traceGenericY T.toAffine))).order = 3 := by
  intro C
  obtain ⟨q,p,comm,hq,fin,card,ev,hx,hy⟩ :=
    firstPeriodVeluDescentPull i π E W D T r s hr hs sur H bound good φ hk coords A B
  have sep := (firstPeriodSpecialInputs r H bound good).1
  have zero : r (0 : H).val = 0 := map_zero r
  obtain ⟨ox,oy⟩ := firstPeriodVeluOrders (W := T.toAffine) A
    (fun h : H => r h.val) zero sep C p hx hy
  refine ⟨q,p,comm,hq,fin,card,ev,hx,hy,ox,oy,
    firstPeriodVeluParameter (W := T.toAffine) A (fun h : H => r h.val) zero sep C p hx hy,?_⟩
  rw [map_div₀,map_one,map_div₀,map_one]
  have ny : A.F 0 (p (traceGenericY T.toAffine)) ≠ 0 := by
    intro h
    rw [h,HahnSeries.order_zero] at oy
    omega
  have diff := HahnSeries.order_mul (div_ne_zero (one_ne_zero : (1 : LaurentSeries k) ≠ 0) ny) ny
  rw [div_mul_cancel₀ _ ny,HahnSeries.order_one,oy] at diff
  omega

#print axioms firstPeriodVeluDescentParameter
end Q484.MixedSlots
