import Q484.HeightFull.MarkedUnitTripleChoice
import Q484.HeightFull.MarkedUnitFourSlope

namespace Q484.Height.MarkedUnit
variable {G L : Type} [AddCommGroup G] [NormedField L]
    (S D : Finset G) (u v q : G)

theorem fourBoundChoice (X Z : G → L) (M : G → G → L) (R : ℝ)
    (hu : u ∉ S) (hv : v ∉ S) (hq : q ∉ S) (ht : u+v+q ∉ S)
    (hD : ∀ d ∈ D, d ∉ S ∧ q-d ∉ S) (hc : 2*S.card < D.card)
    (hs : ∀ x y, validPair S x y →
      M x y ^ 2 = X x + X y + X (x+y) ∧ M x y = Z (x+y) - Z x - Z y) :
    ∃ d ∈ D, validPair S d (q-d) ∧ validPair S u d ∧
      validPair S v (q-d) ∧ validPair S (u+d) (v+(q-d)) ∧
      (‖X u‖ ≤ R → ‖X v‖ ≤ R → ‖X q‖ ≤ R → ‖X (u+v+q)‖ ≤ R →
       ‖X d‖ ≤ R → ‖X (q-d)‖ ≤ R → ‖X (u+d)‖ ≤ R → ‖X (v+(q-d))‖ ≤ R →
       ‖Z u + Z v + Z q - Z (u+v+q)‖ ≤ 4 * Real.sqrt (3*R) ∧
       (∀ [IsUltrametricDist L], ‖Z u + Z v + Z q - Z (u+v+q)‖ ≤ Real.sqrt R)) := by
  obtain ⟨d,hd,a,b,c,e⟩ := triple_choice_finset S D u v q hu hv hq ht hD hc
  refine ⟨d,hd,a,b,c,e,?_⟩
  intro h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  let m := fun x y => Z (x+y) - Z x - Z y
  have control (x y : G) (h : validPair S x y)
      (hx : ‖X x‖ ≤ R) (hy : ‖X y‖ ≤ R) (hz : ‖X (x+y)‖ ≤ R) :
      SlopeControl X m R x y := by
    refine ⟨?_,hx,hy,hz⟩
    dsimp [m]
    rw [← (hs x y h).2,(hs x y h).1]
  have ha := control _ _ a h₅ h₆ (by rwa [show d+(q-d) = q by abel])
  have hb := control _ _ b h₁ h₅ h₇
  have hc' := control _ _ c h₂ h₆ h₈
  have he := control _ _ e h₇ h₈ (by rwa [show u+d+(v+(q-d)) = u+v+q by abel])
  rw [← add_sub_assoc] at he
  exact ⟨fourSlopeBound u v q d X m R Z (fun _ _ => rfl) ha hb hc' he,
    fun [_] => fourSlopeUltra u v q d X m R Z (fun _ _ => rfl) ha hb hc' he⟩

#print axioms fourBoundChoice
end Q484.Height.MarkedUnit
