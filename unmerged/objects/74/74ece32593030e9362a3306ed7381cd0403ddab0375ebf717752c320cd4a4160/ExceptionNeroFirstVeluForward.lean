import Q484.Crystal.ExceptionNeroFirstVeluMark
import Q484.MixedSlots.FirstPeriodBetaDegree

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 3500000

theorem firstVeluForward {k : Type} [Field k] [DecidableEq k]
    (D : WeierstrassCurve k) [D.IsElliptic]
    [Infinite k] [IsAlgClosed k] [DecidableEq D.toAffine.FunctionField]
    [CharP k 3] [PerfectRing k 3] [CharP D.toAffine.FunctionField 3]
    (law : TraceGenericFiber k) (A : TraceAtlas D.toAffine)
    (U : WeierstrassCurve k) [U.IsElliptic] [DecidableEq U.toAffine.FunctionField]
    (C : TraceAtlas U.toAffine) (β : U.toAffine.Point →+ U.toAffine.Point)
    (src : D.toAffine.Point ≃+ U.toAffine.Point)
    (j : Fin 4) (order : Nat.card β.ker = firstDenominator j ^ 2)
    [CharP U.toAffine.FunctionField 3]
    (adj : U.toAffine.Point →+ U.toAffine.Point)
    (pair : ∀ P, β (adj P) = (firstDenominator j ^ 2) • P)
    (rb : TraceRationalMap β) (ra : TraceRationalMap adj)
    (rs : TraceRationalMap src.toAddMonoidHom)
    (ri : TraceRationalMap src.symm.toAddMonoidHom)
    (mul : TraceMultiplyDegree 3 U.toAffine) :
    ∃ f : U.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField,
      tracePullEval A (β.comp src.toAddMonoidHom) f ∧
      (letI := f.toRingHom.toAlgebra
       Module.finrank U.toAffine.FunctionField D.toAffine.FunctionField =
         Nat.card (β.comp src.toAddMonoidHom).ker) ∧
      Finite (β.comp src.toAddMonoidHom).ker := by
  classical
  have pos : 0 < firstDenominator j ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero _ (firstDenominator_ne j))
  have cop : ¬ 3 ∣ firstDenominator j ^ 2 := by fin_cases j <;> decide
  haveI : Finite β.ker := Nat.finite_of_card_ne_zero (by rw [order]; exact pos.ne')
  haveI : Finite (β.comp adj).ker := Nat.finite_of_card_ne_zero (by
    rw [(mul C _ pos (β.comp adj) pair).1 cop]
    exact mul_ne_zero pos.ne' pos.ne')
  haveI : Finite adj.ker := Finite.of_injective
    (fun x : adj.ker => (⟨x.val, by
      change β (adj x.val) = 0
      rw [show adj x.val = 0 from x.property, map_zero]⟩ : (β.comp adj).ker))
    (fun _ _ h => Subtype.ext (congrArg (fun z : (β.comp adj).ker => z.val) h))
  haveI : Finite src.toAddMonoidHom.ker := by
    exact Finite.of_injective (fun _ : src.toAddMonoidHom.ker => ())
      (fun x y _ => Subtype.ext (src.injective ((show src x.val = 0 from x.property).trans (show src y.val = 0 from y.property).symm)))
  haveI : Finite src.symm.toAddMonoidHom.ker := by
    exact Finite.of_injective (fun _ : src.symm.toAddMonoidHom.ker => ())
      (fun x y _ => Subtype.ext (src.symm.injective ((show src.symm x.val = 0 from x.property).trans (show src.symm y.val = 0 from y.property).symm)))
  let forward := β.comp src.toAddMonoidHom
  let backwardMap := src.symm.toAddMonoidHom.comp adj
  have comp (P) : (forward.comp backwardMap) P = (firstDenominator j ^ 2) • P := by
    change β (src (src.symm (adj P))) = _
    rw [src.apply_symm_apply, pair]
  haveI : Finite forward.ker := Finite.of_injective
    (fun x : forward.ker => (⟨src x.val,x.property⟩ : β.ker))
    (fun _ _ h => Subtype.ext (src.injective (congrArg Subtype.val h)))
  haveI : Finite backwardMap.ker := Finite.of_injective
    (fun x : backwardMap.ker => (⟨x.val, src.symm.injective
      (show src.symm (adj x.val) = src.symm 0 from (show src.symm (adj x.val) = 0 from x.property).trans (map_zero src.symm).symm)⟩ : adj.ker))
    (fun _ _ h => Subtype.ext (congrArg (fun z : adj.ker => z.val) h))
  haveI : Finite (forward.comp backwardMap).ker := Nat.finite_of_card_ne_zero (by
    rw [(mul C _ pos (forward.comp backwardMap) comp).1 cop]
    exact mul_ne_zero pos.ne' pos.ne')
  obtain ⟨fb,eb⟩ := (trace_rational_map_iff C C β).mp rb
  obtain ⟨fa,ea⟩ := (trace_rational_map_iff C C adj).mp ra
  obtain ⟨fs,es⟩ := (trace_rational_map_iff A C src.toAddMonoidHom).mp rs
  obtain ⟨fi,ei⟩ := (trace_rational_map_iff C A src.symm.toAddMonoidHom).mp ri
  have rf := (trace_rational_map_iff A C forward).mpr
    ⟨fs.comp fb, trace_formula_compose A C src.toAddMonoidHom β fs fb es eb⟩
  have rg := (trace_rational_map_iff C A backwardMap).mpr
    ⟨fa.comp fi, trace_formula_compose C C adj src.symm.toAddMonoidHom fa fi ea ei⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨f,er,_,dr⟩ := firstPeriodBetaDegree 3 A C forward backwardMap rf rg
    (firstDenominator j) pos cop comp mul law
  exact ⟨f, er, dr, inferInstanceAs (Finite forward.ker)⟩

#print axioms firstVeluForward
end Q484.Crystal.NeroFirstCopy
