import Q484.CrystalFull.Descend72FinitePlaceN7
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve
set_option maxHeartbeats 1200000
theorem descend72FiniteRootN7 {A F K k : Type*}
    [CommRing A] [Nontrivial A] [Field F] [NormedField K] [Field k] [Algebra F K]
    (M : IntermediateField F K) (B : Subring K) [IsLocalRing B]
    (hB : ∀ x : K, x ∈ B ↔ x ∈ M ∧ ‖x‖ ≤ 1)
    (C : ValuationSubring K) (hC : ∀ x : K, x ∈ C ↔ ‖x‖ ≤ 1)
    (τ : ResidueField C ≃+* k) (t : C →+* k) [IsLocalHom t]
    (te : t = τ.toRingHom.comp (residue C))
    (i : A →+* C) (T : WeierstrassCurve A) (Y : WeierstrassCurve k) [Y.IsElliptic]
    (base : T.map (t.comp i) = Y)
    (W : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (g : PowerSeries A →+* B) [IsLocalHom g]
    (hc : ∀ a : A, (g (PowerSeries.C a) : K) = (i a : K))
    (e : VariableChange B)
    (shift : e • W.map g = sliceShift ((T.map PowerSeries.C).map g) l (g PowerSeries.X))
    (origin : e.map (residue B) = 1) :
    ∃ ρ : B →+* C, IsLocalHom ρ ∧ (∀ x : B, (ρ x : K) = (x : K)) ∧
      ∃ U N : WeierstrassCurve C,
      U = (sliceShift ((T.map PowerSeries.C).map g) l (g PowerSeries.X)).map ρ ∧
      N = (W.map g).map ρ ∧ U.map t = Y ∧ U.IsElliptic ∧ N.IsElliptic ∧ N.map t = Y ∧
      (e.map ρ).map t = 1 ∧ e.map ρ • N = U := by
  obtain ⟨ρ,π,inc,hl,comm⟩ := descend72FinitePlaceN7 M B hB C hC τ
  rw [← te] at comm
  have const : ρ.comp (g.comp PowerSeries.C) = i := by
    ext a

    exact (inc (g (PowerSeries.C a))).trans (hc a)
  have hx : residue B (g PowerSeries.X) = 0 := by
    by_contra hn
    have hu := isUnit_of_map_unit g _ ((residue_ne_zero_iff_isUnit _).mp hn)
    have hz := PowerSeries.isUnit_iff_constantCoeff.mp hu
    rw [PowerSeries.constantCoeff_X] at hz
    exact not_isUnit_zero hz
  have hzero : t (ρ (g PowerSeries.X)) = 0 := by
    change (t.comp ρ) _ = _
    rw [comm,RingHom.comp_apply,hx,map_zero]
  let U := (sliceShift ((T.map PowerSeries.C).map g) l (g PowerSeries.X)).map ρ
  have sy : U.map t = Y := by
    unfold U
    have c : (T.map PowerSeries.C).map g = T.map (g.comp PowerSeries.C) := by rw [WeierstrassCurve.map_map]
    have d : (T.map (g.comp PowerSeries.C)).map ρ = T.map i := by rw [WeierstrassCurve.map_map,const]
    rw [sliceShift_map,sliceShift_map,hzero,c,d,WeierstrassCurve.map_map,base]
    ext <;> simp [sliceShift]
  exact ⟨ρ,hl,inc,U,(W.map g).map ρ,rfl,rfl,sy,
    descend72RootModelN7 C ρ t π comm W T l g e shift origin U _ Y rfl rfl sy⟩
#print axioms descend72FiniteRootN7
end Q484.CrystalFull



