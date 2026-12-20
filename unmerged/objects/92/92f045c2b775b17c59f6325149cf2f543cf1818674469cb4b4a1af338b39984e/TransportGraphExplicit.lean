import Q484.CrystalFull.TransportSubPull
import Q484.CrystalFull.TransportSubShift
import Q484.CrystalFull.TransportGraphCoprime
import Q484.CrystalFull.TransportGraphDiagram

namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull
universe u
variable {L : Type u} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
set_option maxHeartbeats 4000000

private theorem lp_shift {M N O : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
    [Module L M] [Module L N] [Module L O] (s : M ≃ₗ[L] N) (r : N ≃ₗ[L] O) (p : M →ₗ[L] O)
    (w : M) : HEq (r (s (((s.trans r).symm.toLinearMap.comp p) w))) (p w) :=
  heq_of_eq ((s.trans r).apply_symm_apply (p w))

theorem transport_graph_explicit (E : WeierstrassCurve L) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool L)
    (ga : represents E T a) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    let C := Algebra.adjoin L ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField)
    ∃ (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField)
      (F : Module.End L (transportSubH1 R C)) (c : L) (d e t : R) (n : ℕ),
      let S := Algebra.adjoin L ({X/(t:E.toAffine.FunctionField),(t:E.toAffine.FunctionField)⁻¹} :
        Set E.toAffine.FunctionField)
      let b := (e:E.toAffine.FunctionField)^3/(t:E.toAffine.FunctionField)^n
      let U := transportOpen R (d:E.toAffine.FunctionField)
      let V := transportOpen S b
      tracePullEval A a pull ∧ (t:E.toAffine.FunctionField) =
        Y - algebraMap L E.toAffine.FunctionField c ∧ d ≠ 0 ∧ e ≠ 0 ∧ IsCoprime d (t*e) ∧
        b ∈ S ∧ (A.F 0 b).coeff 0 ≠ 0 ∧
      ∃ (l : R →ₐ[L] U) (r : C →ₐ[L] V)
        (h : ↥(R ⊔ C : Subalgebra L E.toAffine.FunctionField) →ₐ[L] ↥(U ⊔ V : Subalgebra L E.toAffine.FunctionField))
        (hl : ∀ x : R, h (Subalgebra.inclusion le_sup_left x) = Subalgebra.inclusion le_sup_left (l x))
        (hr : ∀ y : C, h (Subalgebra.inclusion le_sup_right y) = Subalgebra.inclusion le_sup_right (r y))
        (ht : (t:E.toAffine.FunctionField) = Y - algebraMap L E.toAffine.FunctionField c)
        (ny : Y ≠ 0) (nt : (t:E.toAffine.FunctionField) ≠ 0)
        (z j : S) (nz : z ≠ 0) (nj : j ≠ 0) (nc : t*e ≠ 0) (nd : d ≠ 0)
        (co : IsCoprime z j) (cp : IsCoprime (t*e) d)
        (eqz : R ⊔ S = transportOpen S (z:E.toAffine.FunctionField))
        (eqt : R ⊔ transportOpen S (j:E.toAffine.FunctionField) = transportOpen R ((t*e:R):E.toAffine.FunctionField))
        (ej : j.val = b),
        let shift := transportShiftEquiv X Y t.val c ht ny nt
        let refinement := transportSubRefine R S z j (t*e) d nz nj nc nd co cp eqz eqt
        z.val = (t:E.toAffine.FunctionField)⁻¹ ∧
        (∀ x : R, (l x : E.toAffine.FunctionField) = pull (x : E.toAffine.FunctionField)) ∧
        (∀ y : C, (r y : E.toAffine.FunctionField) = pull (y : E.toAffine.FunctionField)) ∧
        (∀ z : ↥(R ⊔ C : Subalgebra L E.toAffine.FunctionField), (h z : E.toAffine.FunctionField) = pull (z : E.toAffine.FunctionField)) ∧
        ∀ w, HEq (refinement (shift (F w))) (transportSubPull R C U V l r h hl hr w) := by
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
  refine ⟨pull,(shift.trans refinement).symm.toLinearMap.comp P,c,d,e,t,n,
    hp,ht,nd,ne,cp,hb,hn,l,r,h,hl,hr,ht,ny,nt,z,j,nz,nj,nc,nd,co.2 hb,cp.symm,
    transport_intersection_right S X Y t.val c ht nt (Algebra.subset_adjoin (by simp)),
    transport_graph_overlap R X t.val e.val n (Algebra.subset_adjoin (by simp))
      t.property e.property nt (fun q => ne (Subtype.ext q)),rfl,rfl,lx,ry,hz,fun w => ?_⟩
  exact lp_shift shift refinement P w

end Q484.Crystal

