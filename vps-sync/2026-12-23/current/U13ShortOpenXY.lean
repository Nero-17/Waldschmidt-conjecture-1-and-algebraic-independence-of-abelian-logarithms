import U13ActualOpenPole

namespace Q484.Height
open Filter Topology
local instance u13XYPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 2800000

theorem u13_short_open_xy (W : WeierstrassCurve.Affine ℤ)
    (p : Nat.Primes) (hW : W.Δ ≠ 0) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    ∃ U : Set (bernardiFibre W p), IsOpen U ∧ 0 ∈ U ∧
      ∀ A : (W.map (Int.castRingHom ℚ)).Point, A ≠ 0 →
        bernardiActualPoint W p.val A ∈ U →
        let P := bernardiActualPoint W p.val A
        bernardiActualX W p.val P + (W.b₂ : ℚ_[p.val]) / 12 ≠ 0 ∧
        2 * bernardiActualY W p.val P +
          (W.a₁ : ℚ_[p.val]) * bernardiActualX W p.val P + (W.a₃ : ℚ_[p.val]) ≠ 0 := by
  letI : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  obtain ⟨U,hU,h0,pole⟩ := u13_actual_open_pole W p hW
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W (fun _ => rfl) p
  obtain ⟨_,hr,hs⟩ := bernardi_actual_origin W p.val
    (bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift)
  let l := comap (bernardiActualPoint W p.val) (𝓝 0)
  let r := fun A : (W.map (Int.castRingHom ℚ)).Point =>
    (bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
  let s := fun A : (W.map (Int.castRingHom ℚ)).Point => (bernardiY A : ℚ_[p.val])⁻¹
  let B := (W.b₂ : ℚ_[p.val]) / 12
  let D := fun A => 1 + W.a₁*r A + W.a₃*s A - W.a₂*r A^2 -
    W.a₄*r A*s A - W.a₆*s A^2 + B*r A^2
  let F := fun A => 2 + W.a₁*r A + W.a₃*s A
  have c (a : ℚ_[p.val]) : Tendsto (fun _ => a) l (𝓝 a) := tendsto_const_nhds
  have hd : Tendsto D l (𝓝 1) := by
    simpa [D,r,s,l] using ((((((c 1).add ((c W.a₁).mul hr)).add ((c W.a₃).mul hs)).sub
      ((c W.a₂).mul (hr.pow 2))).sub (((c W.a₄).mul hr).mul hs)).sub
      ((c W.a₆).mul (hs.pow 2))).add ((c B).mul (hr.pow 2))
  have hf : Tendsto F l (𝓝 2) := by
    simpa [F,r,s,l] using ((c 2).add ((c W.a₁).mul hr)).add ((c W.a₃).mul hs)
  have common : ∀ᶠ A in l, D A ≠ 0 ∧ F A ≠ 0 :=
    (hd.eventually_ne one_ne_zero).and (hf.eventually_ne (by norm_num))
  obtain ⟨V,hV,hsub⟩ := Filter.mem_comap.mp common
  obtain ⟨O,hOV,hopen,hzero⟩ := mem_nhds_iff.mp hV
  refine ⟨U ∩ O,hU.inter hopen,⟨h0,hzero⟩,?_⟩
  intro A ha hA P
  obtain ⟨dne,fne⟩ := @hsub A (show bernardiActualPoint W p.val A ∈ V from hOV hA.2)
  have ny : (bernardiY A : ℚ_[p.val]) ≠ 0 := by exact_mod_cast (pole A ha hA.1).1
  obtain ⟨hn,_⟩ := bernardiActualPoint_coordinates W p.val A ha
  have eq := ((W.map (Int.castRingHom ℚ_[p.val])).equation_iff _ _).mp hn.1
  change (bernardiY A : ℚ_[p.val]) ^ 2 + W.a₁ * (bernardiX A : ℚ_[p.val]) *
    (bernardiY A : ℚ_[p.val]) + W.a₃ * (bernardiY A : ℚ_[p.val]) =
    (bernardiX A : ℚ_[p.val]) ^ 3 + W.a₂ * (bernardiX A : ℚ_[p.val]) ^ 2 +
    W.a₄ * (bernardiX A : ℚ_[p.val]) + W.a₆ at eq
  have dx : D A = ((bernardiX A : ℚ_[p.val]) + B) * r A ^ 2 := by
    unfold D r s
    field_simp
    linear_combination eq
  have fy : F A = (2 * (bernardiY A : ℚ_[p.val]) +
      W.a₁ * (bernardiX A : ℚ_[p.val]) + W.a₃) / (bernardiY A : ℚ_[p.val]) := by
    unfold F r s
    field_simp
  dsimp only [P]
  rw [(bernardiActualXY_map W p.val A).1, (bernardiActualXY_map W p.val A).2]
  constructor
  · intro e
    change (bernardiX A : ℚ_[p.val]) + B = 0 at e
    exact dne (by rw [dx, e, zero_mul])
  · intro e
    exact fne (by rw [fy, e, zero_div])

#print axioms u13_short_open_xy
end Q484.Height
