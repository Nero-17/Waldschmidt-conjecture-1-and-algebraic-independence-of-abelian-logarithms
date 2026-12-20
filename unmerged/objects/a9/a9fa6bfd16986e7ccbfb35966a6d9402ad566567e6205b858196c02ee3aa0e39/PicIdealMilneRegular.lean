import Q484.HeightFull.RankMilneAlgebraic
import Q484.Crystal.PairFinite

namespace Q484.HeightFull
open Q484.Crystal Filter MvPolynomial
open scoped Classical

/-- Local rational coordinates in translated affine charts. The displayed
point must itself be in the domain of both fractions. On a smooth projective
curve the omitted finite set is closed. -/
def picMilneTranslatedRegular (E : WeierstrassCurve.Affine ℂ) (u : E.Point → E.Point) : Prop :=
  ∀ a b z : E.Point, z ∈ affineOpen E → u (a+z) + b ∈ affineOpen E →
    ∃ P Q, onGraph E P Q z (u (a+z) + b) ∧
      ∀ᶠ y in cofinite, onGraph E P Q y (u (a+y) + b)

theorem picIdealMilneTranslate (E : WeierstrassCurve.Affine ℂ)
    (u : E.Point → E.Point) (hu : picMilneTranslatedRegular E u) (c d : E.Point) :
    picMilneTranslatedRegular E (fun x => u (c+x)+d) := by
  intro a b z hz hw
  simpa only [add_assoc] using hu (c+a) (d+b) z hz (by simpa only [add_assoc] using hw)

theorem picIdealMilneEqualizer (E : WeierstrassCurve.Affine ℂ) [E.IsElliptic]
    (u v : E.Point → E.Point) (hu : picMilneTranslatedRegular E u) (hv : picMilneTranslatedRegular E v) :
    Set.Finite {x | u x = v x} ∨ u = v := by
  letI : Infinite E.Point := infinite_affine_points E
  by_cases fin : Set.Finite {x | u x = v x}
  · exact Or.inl fin
  right
  funext x
  obtain ⟨z,hz⟩ := (affineOpen_finite E).exists_notMem
  have az : z ∈ affineOpen E := not_not.mp hz
  let a := x - z
  have ax : a + z = x := sub_add_cancel x z
  have bad (p : E.Point) : ((fun b => p + b) ⁻¹' (affineOpen E)ᶜ).Finite :=
    (affineOpen_finite E).preimage (add_right_injective p).injOn
  obtain ⟨b,hb⟩ := ((bad (u (a+z))).union (bad (v (a+z)))).exists_notMem
  have au : u (a+z) + b ∈ affineOpen E := by
    by_contra he
    exact hb (Or.inl he)
  have av : v (a+z) + b ∈ affineOpen E := by
    by_contra he
    exact hb (Or.inr he)
  obtain ⟨P,Q,hp,hp'⟩ := hu a b z az au
  obtain ⟨A,B,ha,ha'⟩ := hv a b z az av
  suffices u (a+z) + b = v (a+z) + b by
    rw [ax] at this
    exact add_right_cancel this
  apply affineCoords_inj E au av
  funext i
  rw [hp.2.2.2 i,ha.2.2.2 i]
  apply (div_eq_div_iff (hp.2.1 i) (ha.2.1 i)).mpr
  by_contra ne
  have nz : eval (affineCoords E z) (P i * B i - A i * Q i) ≠ 0 := by
    rw [map_sub,map_mul,map_mul]
    exact sub_ne_zero.mpr ne
  have diff : ∀ᶠ y in cofinite, u (a+y) ≠ v (a+y) := by
    filter_upwards [hp',ha',affine_polynomial_cofinite E _ z az nz] with y h₁ h₂ h₃
    intro eq
    apply h₃.2
    rw [map_sub,map_mul,map_mul,sub_eq_zero]
    apply (div_eq_div_iff (h₁.2.1 i) (h₂.2.1 i)).mp
    rw [← h₁.2.2.2 i, ← h₂.2.2.2 i, eq]
  change Set.Finite {y | ¬ u (a+y) ≠ v (a+y)} at diff
  apply fin
  apply (diff.image (fun y => a+y)).subset
  intro y hy
  refine ⟨-a+y,?_,add_neg_cancel_left a y⟩
  change u y = v y at hy
  rw [Set.mem_setOf_eq,add_neg_cancel_left]
  exact fun h => h hy

/-- Milne EC I.4.18–19 and V.7.1 give extension from the cofinite
domain of the fractions. Translation stability and the finite equalizer
alternative are proved here directly on the same affine charts. -/
theorem picIdealMilneRegular
    (ext : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic],
      RankMilneExtension W (picMilneTranslatedRegular W.toAffine))
    (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    RankMilneRegularCurve W (picMilneTranslatedRegular W.toAffine) :=
  ⟨ext W,picIdealMilneTranslate W.toAffine,picIdealMilneEqualizer W.toAffine⟩

#print axioms picIdealMilneRegular
#print axioms picIdealMilneEqualizer
end Q484.HeightFull
