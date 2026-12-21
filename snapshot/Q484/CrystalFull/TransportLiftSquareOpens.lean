import Q484.CrystalFull.TransportLiftSquareShift
import Q484.CrystalFull.TransportSubPull
import Q484.CrystalFull.TransportSubShift
import Q484.CrystalFull.TransportGraphCoprime
import Q484.CrystalFull.TransportGraphDiagram

namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull
universe u
variable {L : Type u} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
set_option maxHeartbeats 4000000


theorem transport_lift_opens {ι : Type*} [Finite ι] (E : WeierstrassCurve L) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : ι → AddMonoid.End E.toAffine.Point) (T : ι → Bool × Bool → MvPolynomial Bool L)
    (g : ∀ i, represents E (T i) (β i)) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    ∃ c : L, ∀ i, (∀ P, P ≠ 0 → β i P = 0 →
      affineCoords E.toAffine P true - c ≠ 0 ∧ affineCoords E.toAffine (-P) true - c ≠ 0) ∧
    ∃ (pull : E.toAffine.FunctionField →ₐ[L] E.toAffine.FunctionField) (d e t : R) (n : ℕ),
      let S := Algebra.adjoin L ({X/(t:E.toAffine.FunctionField),(t:E.toAffine.FunctionField)⁻¹} :
        Set E.toAffine.FunctionField)
      let b := (e:E.toAffine.FunctionField)^3/(t:E.toAffine.FunctionField)^n
      let U := transportOpen R (d:E.toAffine.FunctionField)
      let V := transportOpen S b
      tracePullEval A (β i) pull ∧ (t:E.toAffine.FunctionField) =
        Y - algebraMap L E.toAffine.FunctionField c ∧ d ≠ 0 ∧ e ≠ 0 ∧ IsCoprime d (t*e) ∧
        b ∈ S ∧ (A.F 0 b).coeff 0 ≠ 0 ∧

      R ≤ U ∧ S ≤ V ∧ R ≤ U.comap pull ∧ S ≤ V.comap pull ∧
      R ⊔ V = transportOpen R (t.val*e.val) ∧
      R ⊔ S = transportOpen S t.val⁻¹ ∧
      (∀ hb : b ∈ S, IsCoprime (⟨t.val⁻¹,Algebra.subset_adjoin (by simp)⟩ : S) (⟨b,hb⟩ : S)) ∧
      Nonempty (transportSubH1 R S ≃ₗ[L] transportSubH1 U V) := by
  intro X Y R
  classical
  letI (i : ι) : Finite (β i).ker := finite_kernel_of_graph (g i)
  obtain ⟨c,hc⟩ := ((Set.finite_range (fun x : Σ i, (β i).ker =>
      affineCoords E.toAffine x.2.val true)).union
    (Set.finite_range (fun x : Σ i, (β i).ker => (A.F x.2.val Y).coeff 0))).exists_notMem
  refine ⟨c,fun i => ⟨?_,?_⟩⟩
  · intro P _ h
    have hn : β i (-P) = 0 := by rw [map_neg,h,neg_zero]
    exact ⟨sub_ne_zero.mpr (fun e => hc (Or.inl ⟨⟨i,⟨P,h⟩⟩,e⟩)),
      sub_ne_zero.mpr (fun e => hc (Or.inl ⟨⟨i,⟨-P,hn⟩⟩,e⟩))⟩
  obtain ⟨pull,d,e,t,hp,ht,nd,ne,cp,dx,dy,ex,ey,ox,oy⟩ :=
    transport_lift_shift E A (β i) (T i) (g i) c (by
      rintro ⟨p,hp⟩
      exact hc (Or.inr ⟨⟨i,p⟩,hp⟩))
  have clear := transport_shift_infinity E (A.F 0) X Y A.ox A.oy
    ((equation_iff ..).mp (trace_generic_nonsingular E.toAffine).1)
    e.val e.property (fun h => ne (Subtype.ext h)) c
  change (t:E.toAffine.FunctionField) = Y - algebraMap L E.toAffine.FunctionField c at ht
  rw [← ht] at clear
  obtain ⟨n,hb,_,hn,hc'⟩ := clear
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
  let refinement := transportSubRefine R S z j (t*e) d nz nj nc nd (co.2 hb) cp.symm
    (transport_intersection_right S X Y t.val c ht nt (Algebra.subset_adjoin (by simp)))
    (transport_graph_overlap R X t.val e.val n (Algebra.subset_adjoin (by simp))
      t.property e.property nt (fun q => ne (Subtype.ext q)))

  refine ⟨pull,d,e,t,n,hp,ht,nd,ne,cp,hb,hn,le_sup_left,le_sup_left,?_,?_,?_,?_,co.2,⟨refinement⟩⟩
  · exact transport_restrict_pair pull X Y R d.val (fun h => nd (Subtype.ext h)) dx dy
  · exact transport_restrict_pair pull (X/t.val) t.val⁻¹ S b (fun h => nj (Subtype.ext h))
      (hc' _ ex ox) (hc' _ ey oy)
  · exact transport_graph_overlap R X t.val e.val n (Algebra.subset_adjoin (by simp))
      t.property e.property nt (fun q => ne (Subtype.ext q))
  · exact transport_intersection_right S X Y t.val c ht nt (Algebra.subset_adjoin (by simp))
#print axioms transport_lift_opens
end Q484.Crystal
