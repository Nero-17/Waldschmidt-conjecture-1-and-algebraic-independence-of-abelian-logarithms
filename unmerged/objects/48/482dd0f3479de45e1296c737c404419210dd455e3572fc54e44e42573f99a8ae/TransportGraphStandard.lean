import Q484.CrystalFull.TransportGraphExplicit
import Q484.CrystalFull.TransportStandardEmbedding
namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull
universe u
variable {L : Type u} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true

theorem transport_graph_standard (E : WeierstrassCurve L) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool L)
    (ga : represents E T a) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    let C := Algebra.adjoin L ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField)
    ∃ (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField)
      (F : Module.End L (transportH1 E)) (c : L) (d e t : R) (n : ℕ),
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
        ∀ w, HEq (refinement (shift (transportStandardEmbedding E ny (F w)))) (transportSubPull R C U V l r h hl hr (transportStandardEmbedding E ny w)) := by
  intro X Y R C
  obtain ⟨pull,F,c,d,e,t,n,hp,ht,nd,ne,cp,hb,hn,l,r,h,hl,hr,ht',ny,nt,z,j,nz,nj,nc,nd',
    co,cp',eqz,eqt,ej,ez,lx,ry,hz,H⟩ := transport_graph_explicit E A a T ga
  let ι := transportStandardEmbedding E ny
  refine ⟨pull,ι.symm.toLinearMap.comp (F.comp ι.toLinearMap),c,d,e,t,n,hp,ht,nd,ne,cp,hb,hn,
    l,r,h,hl,hr,ht',ny,nt,z,j,nz,nj,nc,nd',co,cp',eqz,eqt,ej,ez,lx,ry,hz,fun w => ?_⟩
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,ι,LinearEquiv.apply_symm_apply]
  exact H (ι w)

end Q484.Crystal
