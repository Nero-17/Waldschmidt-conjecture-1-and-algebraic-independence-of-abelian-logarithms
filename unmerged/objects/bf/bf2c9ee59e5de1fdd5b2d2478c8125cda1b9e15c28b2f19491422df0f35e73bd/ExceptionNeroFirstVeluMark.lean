import Q484.MixedSlots.FirstPeriodVeluDescentDegree
import Q484.Crystal.ExceptionNeroFirstPeriodMarkNative
import Q484.MixedSlots.FirstPeriodGoodTransport

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 3500000

theorem firstVeluMark {R K k : Type} [CommRing R] [Field K] [Field k]
    [DecidableEq K] [DecidableEq k] (i : R →+* K) (π : R →+* k)
    (E W : WeierstrassCurve K) [E.IsElliptic] [W.IsElliptic]
    (D T : WeierstrassCurve k) [D.IsElliptic] [T.IsElliptic]
    (r : E.toAffine.Point →+ D.toAffine.Point) (s : W.toAffine.Point →+ T.toAffine.Point)
    (hr : TracePointResidue i π E D r) (hs : TracePointResidue i π W T s)
    (sur : Function.Surjective r) (H : AddSubgroup E.toAffine.Point) [Fintype H] [DecidableEq H]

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
    [CharP k 3] [PerfectRing k 3] [CharP D.toAffine.FunctionField 3]
    (law : TraceGenericFiber k) (A : TraceAtlas D.toAffine) (B : TraceAtlas T.toAffine)
    (U : WeierstrassCurve k) [U.IsElliptic] [DecidableEq U.toAffine.FunctionField]
    (C : TraceAtlas U.toAffine) (β : U.toAffine.Point →+ U.toAffine.Point)
    (src : D.toAffine.Point ≃+ U.toAffine.Point)
    (hH : ∀ x, x ∈ H ↔ 4900 • x = 0 ∧ β (src (r x)) = 0)
    (j : Fin 4) (order : Nat.card β.ker = firstDenominator j ^ 2)
    (f : U.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField)
    (er : tracePullEval A (β.comp src.toAddMonoidHom) f)
    (dr : letI := f.toRingHom.toAlgebra
          Module.finrank U.toAffine.FunctionField D.toAffine.FunctionField =
            Nat.card (β.comp src.toAddMonoidHom).ker) :
    ∃ (q : D.toAffine.Point →+ T.toAffine.Point) (p : T.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField)
      (b : T.toAffine.Point ≃+ U.toAffine.Point) (v : VariableChange k),
      (∀ P, q (r P) = s (φ P)) ∧ q.ker = H.map r ∧
      Finite q.ker ∧ Nat.card q.ker = Nat.card H ∧ tracePullEval A q p ∧
      (letI := p.toRingHom.toAlgebra
       Module.finrank T.toAffine.FunctionField D.toAffine.FunctionField = Nat.card q.ker) ∧
      v • T = U ∧ (∀ P, b (q P) = β (src P)) ∧
      (∀ P, b (s (φ P)) = β (src (r P))) ∧
      (∀ x, x ≠ 0 →
        affineCoords U.toAffine (b x) false = traceChangeX v (affineCoords T.toAffine x false) ∧
        affineCoords U.toAffine (b x) true = traceChangeY v (affineCoords T.toAffine x false)
          (affineCoords T.toAffine x true)) ∧
      ∀ b' : T.toAffine.Point ≃+ U.toAffine.Point, (∀ P, b' (q P) = β (src P)) → b' = b := by
  have bound : H ≤ killedBy 4900 E.toAffine.Point := fun x hx => ((hH x).mp hx).1
  obtain ⟨q,p,comm,hq,fin,card,ev,dp⟩ := firstPeriodVeluDescentDegree i π E W D T r s hr hs sur H bound good φ hk coords law A B
  have moved := firstPeriodGoodTransport (AddEquiv.refl E.toAffine.Point) src r good
  obtain ⟨b,v,hv,hb,xy,uniq⟩ := firstPeriodMarkNative T U A B C q β src r H hq hH moved j order p ev f er dp dr
  refine ⟨q,p,b,v,comm,hq,fin,card,ev,dp,hv,hb,?_,xy,uniq⟩
  intro P
  rw [← comm,hb]

#print axioms firstVeluMark
end Q484.Crystal.NeroFirstCopy
