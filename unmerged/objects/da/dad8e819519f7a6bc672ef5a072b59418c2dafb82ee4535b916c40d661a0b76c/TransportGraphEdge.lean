import Q484.CrystalFull.TransportShiftEdge
import Q484.CrystalFull.TransportStandardEdge
import Q484.CrystalFull.TransportSubPull
import Q484.CrystalFull.TransportSubShift
import Q484.CrystalFull.TransportGraphCoprime
import Q484.CrystalFull.TransportGraphDiagram

namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull
universe u
variable {L : Type u} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
set_option maxHeartbeats 4000000

theorem transport_graph_edge (E : WeierstrassCurve L) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool L)
    (ga : represents E T a) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    let C := Algebra.adjoin L ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField)
    ∃ (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField)
      (F : Module.End L (transportSubH1 R C)), tracePullEval A a pull ∧
      ∀ w, transportSubEdge R C (F w) = transportModPull pull (transportSubEdge R C w) := by
  intro X Y R C
  obtain ⟨pull,c,d,e,t,n,hp,ht,nd,ne,cp,hb,hn,l,r,h,lx,ry,hz,hl,hr⟩ :=
    transport_graph_diagram E A a T ga
  let S := Algebra.adjoin L ({X/(t:E.toAffine.FunctionField),(t:E.toAffine.FunctionField)⁻¹} :
    Set E.toAffine.FunctionField)
  let b := (e:E.toAffine.FunctionField)^3/(t:E.toAffine.FunctionField)^n
  let U := transportOpen R (d:E.toAffine.FunctionField)
  let V := transportOpen S b
  have co := transport_graph_coprime E (A.F 0) X Y A.ox A.oy
    ((equation_iff ..).mp (trace_generic_nonsingular E.toAffine).1) c b hn
  change (t:E.toAffine.FunctionField) = Y - algebraMap L E.toAffine.FunctionField c at ht
  rw [← ht] at co
  have nt : (t:E.toAffine.FunctionField) ≠ 0 := co.1
  have ny : Y ≠ 0 := by
    intro hy
    have oy : (A.F 0 Y).order = -3 := A.oy
    rw [hy,map_zero,HahnSeries.order_zero] at oy
    omega
  let z : S := ⟨(t:E.toAffine.FunctionField)⁻¹,Algebra.subset_adjoin (by simp)⟩
  let j : S := ⟨b,hb⟩
  have nz : z ≠ 0 := fun q => inv_ne_zero nt (congrArg Subtype.val q)
  have nj : j ≠ 0 := by
    intro q
    have q' : b = 0 := congrArg Subtype.val q
    apply hn
    change (A.F 0 b).coeff 0 = 0
    rw [q',map_zero,HahnSeries.coeff_zero]
  have nc : t*e ≠ 0 := mul_ne_zero (fun q => nt (congrArg Subtype.val q)) ne
  let shift := transportShiftEquiv X Y t.val c ht ny nt
  let refinement := transportSubRefine R S z j (t*e) d nz nj nc nd (co.2 hb) cp.symm
    (transport_intersection_right S X Y t.val c ht nt (Algebra.subset_adjoin (by simp)))
    (transport_graph_overlap R X t.val e.val n (Algebra.subset_adjoin (by simp))
      t.property e.property nt (fun q => ne (Subtype.ext q)))
  let P := transportSubPull R C U V l r h hl hr
  have hs (v : transportSubH1 R C) : transportSubEdge R S (shift v) = transportSubEdge R C v :=
    transport_shift_edge X Y t.val c ht ny nt v
  have hr' (v : transportSubH1 R S) : transportSubEdge U V (refinement v) = transportSubEdge R S v :=
    transport_double_edge R S z j (t*e) d nz nj nc nd (co.2 hb) cp.symm
      (transport_intersection_right S X Y t.val c ht nt (Algebra.subset_adjoin (by simp)))
      (transport_graph_overlap R X t.val e.val n (Algebra.subset_adjoin (by simp))
        t.property e.property nt (fun q => ne (Subtype.ext q))) v
  let m := shift.trans refinement
  have hm (v : transportSubH1 R C) : transportSubEdge U V (m v) = transportSubEdge R C v :=
    (hr' (shift v)).trans (hs v)
  refine ⟨pull,m.symm.toLinearMap.comp P,hp,fun w => ?_⟩
  change transportSubEdge R C (m.symm (P w)) = _
  rw [← hm,m.apply_symm_apply]
  exact transport_sub_edge_pull R C U V l r h hl hr pull lx w

end Q484.Crystal
