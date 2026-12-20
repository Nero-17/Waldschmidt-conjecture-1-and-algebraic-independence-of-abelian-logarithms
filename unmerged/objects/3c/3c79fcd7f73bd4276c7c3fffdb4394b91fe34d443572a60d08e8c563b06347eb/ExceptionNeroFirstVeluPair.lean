import Q484.Crystal.ExceptionNeroFirstVeluMark
import Q484.MixedSlots.FirstPeriodBetaDegree

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 3500000

theorem firstVeluPair {R K k : Type} [CommRing R] [Field K] [Field k]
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
    [CharP U.toAffine.FunctionField 3]
    (adj : U.toAffine.Point →+ U.toAffine.Point)
    (pair : ∀ P, β (adj P) = (firstDenominator j ^ 2) • P)
    (rb : TraceRationalMap β) (ra : TraceRationalMap adj)
    (rs : TraceRationalMap src.toAddMonoidHom)
    (ri : TraceRationalMap src.symm.toAddMonoidHom)
    (mul : TraceMultiplyDegree 3 U.toAffine) :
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
  exact firstVeluMark i π E W D T r s hr hs sur H good φ hk coords law A B U C β src hH j order f er dr

#print axioms firstVeluPair
end Q484.Crystal.NeroFirstCopy
