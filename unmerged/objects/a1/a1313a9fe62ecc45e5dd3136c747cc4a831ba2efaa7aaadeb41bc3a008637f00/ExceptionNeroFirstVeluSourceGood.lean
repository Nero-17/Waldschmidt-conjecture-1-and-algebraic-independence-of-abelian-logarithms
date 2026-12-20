import Q484.Crystal.ExceptionNeroFirstVeluActualGood
import Q484.Crystal.ExceptionNeroFirstVeluForward
import Q484.MixedSlots.FirstPeriodVeluConstant
import Q484.MixedSlots.FirstPeriodVeluKernelEquiv
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 3500000

theorem firstVeluSourceGood {R K k : Type} [CommRing R] [Field K] [Field k]
    [DecidableEq K] [DecidableEq k] (i : R →+* K) (π : R →+* k)
    (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve k) [D.IsElliptic]
    (r : E.toAffine.Point →+ D.toAffine.Point)
    (hr : TracePointResidue i π E D r)
    (sur : Function.Surjective r) (H : AddSubgroup E.toAffine.Point) [Fintype H] [DecidableEq H]

    (good : ∃ e : killedBy 4900 E.toAffine.Point ≃+ killedBy 4900 D.toAffine.Point,
      ∀ x, (e x).val = r x.val)
    [Infinite D.toAffine.Point]
    [Infinite k] [IsAlgClosed k] [DecidableEq D.toAffine.FunctionField]
    
    [CharP k 3] [PerfectRing k 3] [CharP D.toAffine.FunctionField 3]
    (law : TraceGenericFiber k) (A : TraceAtlas D.toAffine)
    (U : WeierstrassCurve k) [U.IsElliptic] [DecidableEq U.toAffine.FunctionField]
    (C : TraceAtlas U.toAffine) (β : U.toAffine.Point →+ U.toAffine.Point)
    (src : D.toAffine.Point ≃+ U.toAffine.Point)
    (hH : ∀ x, x ∈ H ↔ 4900 • x = 0 ∧ β (src (r x)) = 0)
    (j : Fin 4) (order : Nat.card β.ker = firstDenominator j ^ 2)
    [CharP U.toAffine.FunctionField 3]
    (adj : U.toAffine.Point →+ U.toAffine.Point)
    (pair : ∀ P, β (adj P) = (firstDenominator j ^ 2) • P)
    (rb : TraceRationalMap β) (ra : TraceRationalMap adj)
    (rs : TraceRationalMap src.toAddMonoidHom)
    (ri : TraceRationalMap src.symm.toAddMonoidHom)
    (mul : TraceMultiplyDegree 3 U.toAffine)
    (hi : Function.Injective i)
    (M : WeierstrassCurve R) (G : WeierstrassCurve K) (T : WeierstrassCurve k)
    (hg : M.map i = G) (ht : M.map π = T)
    (eq : ∀ P : E.toAffine.Point, P ∉ H →
      G.toAffine.Equation ((∑ h : H, affineCoords E.toAffine (P+h.val) false) -
        ∑ h ∈ Finset.univ.erase (0:H), affineCoords E.toAffine h.val false)
        (∑ h : H, affineCoords E.toAffine (P+h.val) true)) :
    T.IsElliptic ∧ ∃ v : VariableChange k, v • T = U := by
  classical
  obtain ⟨p,ev,deg,fin⟩ := firstVeluForward D law A U C β src j order adj pair rb ra rs ri mul
  letI : Finite (β.comp src.toAddMonoidHom).ker := fin
  letI : Fintype (Multiplicative (β.comp src.toAddMonoidHom).ker) := Fintype.ofFinite _
  obtain ⟨f,hf⟩ := firstPeriodVeluKernelEquiv j r src β H hH good order
  obtain ⟨x,hx,_⟩ := firstPeriodVeluConstant i π E D r hr H (fun z hz => ((hH z).mp hz).1) good
  apply firstVeluActualGood i π E D U r hr A C (β.comp src.toAddMonoidHom) p ev deg H f hf
    hi sur M G T hg ht x hx
  rw [hx]
  exact eq

#print axioms firstVeluSourceGood
end Q484.Crystal.NeroFirstCopy
