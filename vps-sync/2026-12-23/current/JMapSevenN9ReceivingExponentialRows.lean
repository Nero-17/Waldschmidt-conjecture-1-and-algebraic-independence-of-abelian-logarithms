import JMapSevenN9ReceivingDivisionLabels
import Q484.Main.LocalDivisions
import Q484.Division.ReceivePadic
open Filter Topology

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical Fin.CommRing NumberField
namespace Q484.Local
open Q484.Geometry Q484.Division Q484.Readout Q484.U3Common Q484.OneEquation Q484.Mixed
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
private theorem n9ShiftUnique {D G : Type} [AddCommGroup D] [AddCommGroup G]
    (g : D → G) (d : D) (z y : G) (h : ∃! x, y = z + g x) :
    ∃! x, y = g (x + d) + z := by
  obtain ⟨x,hx,uniq⟩ := h
  refine ⟨x-d,?_,?_⟩
  · change y = g (x - d + d) + z
    rw [sub_add_cancel]
    exact hx.trans (add_comm z (g x))
  · intro w hw
    change y = g (w + d) + z at hw
    exact eq_sub_iff_add_eq.mpr (uniq (w+d) (hw.trans (add_comm _ _)))

private theorem n9ShiftMap {D H G : Type} [AddCommGroup D] [AddCommGroup H] [AddCommGroup G]
    (r : H →+ G) (a : D →+ H) (Q : H) (d : D) (z : G) (hd : r Q - r (a d) = z)
    (j : ℕ) (x : D) : r (j • Q + a x) = r (a (x + j • d)) + j • z := by
  simp only [← hd, map_add, map_nsmul, smul_sub]
  abel

variable {n N : ℕ} [NeZero N]
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
theorem n9ReceivingExponentialRows [NumberField K] [Algebra K ℂ]
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω] (R : E.points) (per : Periods E R n)
    (L : IntermediateField K Ω) [NumberField L] (reps : Finset (L →ₐ[ℚ] ℂ))
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod N) →+ fieldRows E.total L)
    (rows : ∀ i : ↥reps, U10PeriodRow E Ω R per N L i.val (Q i) (a i))
    (rel : ∀ i j, GridRelabel (Q i) (Q j) (a i) (a j))
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (u : ↥(receivingPlaces L v₀)) (hM : A.MilneFiniteFlat) (hN : ¬ p ∣ N) :
    let v := (receivingIndex L v₀).symm u
    let B := receiveField L p v₀ v
    letI : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
    let σ : L →ₐ[K] B := { algebraMap L B with commutes' := fun _ => rfl }
    let r := receivingPoints E σ
    let R_B := restrictPoints E.total (fieldPointArrow K B) R
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace B V]
      (exp : V → E.ambientPoints B), exp 0 = 0 →
      (∀ᶠ w in 𝓝 (0 : V × V), exp (w.1 + w.2) = exp w.1 + exp w.2) →
      ∀ W : Set V, W ∈ 𝓝 0 →
      ∃ U : Set V, IsOpen U ∧ 0 ∈ U ∧ U ⊆ W ∧
      ∀ x ∈ U, exp x = R_B →
        let z := exp ((N : B)⁻¹ • x)
        (∀ c : B, ‖c‖ ≤ 1 → c • x ∈ W) ∧ (N : B)⁻¹ • x ∈ W ∧ N • z = R_B ∧
        (∀ j : ℕ, ‖(j : B) / (N : B)‖ ≤ 1 ∧ ((j : B) / (N : B)) • x ∈ W ∧
          j • z = exp (((j : B) / (N : B)) • x)) ∧
        (∃! d : ↥reps → (Fin n → ZMod N), ∀ ρ, r (Q ρ) - r (a ρ (d ρ)) = z) ∧
        (∀ (j : ℕ) (Y : E.ambientPoints B), N • Y = j • R_B →
          ∀ ρ, ∃! w, Y = j • z + r (a ρ w)) ∧
        ∀ d : ↥reps → (Fin n → ZMod N), (∀ ρ, r (Q ρ) - r (a ρ (d ρ)) = z) →
          (∀ τ, N9OffsetFamily E σ Q a τ (d τ)) ∧
          (∀ i j w (T : (Fin n → ZMod N) ≃+ (Fin n → ZMod N)), a i w = Q j - Q i →
            (∀ y, a i (T y) = a j y) → d i = T (d j) - w) ∧
          ∀ (ρ : ↥reps) (j : ℕ),
            Function.Bijective (fun y : Fin n → ZMod N => y + j • d ρ) ∧
            (∀ y, r (j • Q ρ + a ρ y) = r (a ρ (y + j • d ρ)) + j • z) ∧
            (∀ y, r (j • Q ρ + a ρ y) = r (a ρ (y + j • d ρ)) +
              exp (((j : B) / (N : B)) • x)) ∧
            (∀ y, N • r (j • Q ρ + a ρ y) = j • R_B) ∧
            ∀ Y : E.ambientPoints B, N • Y = j • R_B →
              ∃! y, Y = r (j • Q ρ + a ρ y) := by
  intro v B σ r R_B
  letI : Algebra K B := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
  have large : 1 < ‖(p : B)⁻¹‖ := by
    rw [norm_inv, receive_norm_cast L p v₀ v, inv_inv]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  letI : NontriviallyNormedField B :=
    { (inferInstance : NormedField B) with non_trivial := ⟨_,large⟩ }
  intro V inst spaceV exp h0 ha W hw
  have hloc := Q484.Main.local_divisions (L := B) p exp h0 ha W hw
  obtain ⟨U,hsub,hopen,hmem⟩ := mem_nhds_iff.mp (Filter.inter_mem hw hloc)
  refine ⟨U,hopen,hmem,fun _ hu => (hsub hu).1,?_⟩
  intro x hx he z
  have here := (hsub hx).2
  obtain ⟨hdiv,row⟩ := here.2 N hN
  have hz : N • z = R_B := hdiv.trans he
  have unit : ‖(N : B)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] B) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN)
  have bound (j : ℕ) : ‖(j : B) / (N : B)‖ ≤ 1 := by
    rw [norm_div,unit,div_one]
    exact (local_norm p B).2.2.2 j
  obtain ⟨unique,allRows,coherent⟩ :=
    n9ReceivingDivisionLabels E Ω R per L reps Q a rows rel p v₀ u hM z hz
  refine ⟨here.1,here.1 _ (by rw [norm_inv,unit,inv_one]),hz,
    fun j => ⟨bound j,here.1 _ (bound j),(row j).symm⟩,unique,allRows,?_⟩
  intro d hd
  obtain ⟨offset,changeRow⟩ := coherent d hd
  refine ⟨offset,changeRow,?_⟩
  intro ρ j
  have shift := n9ShiftMap r (a ρ) (Q ρ) (d ρ) z (hd ρ) j
  refine ⟨(Equiv.addRight (j • d ρ)).bijective,shift,?_,?_,?_⟩
  · intro y
    rw [shift y,row j]
  · intro y
    have tors (w : Fin n → ZMod N) : N • w = 0 := by
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
    rw [shift y, smul_add, ← map_nsmul, ← map_nsmul, tors, map_zero, map_zero,
      zero_add, smul_comm N j z, hz]
  · intro Y hY
    simp only [shift]
    exact n9ShiftUnique (fun w => r (a ρ w)) (j • d ρ) (j • z) Y (allRows j Y hY ρ)

#print axioms n9ReceivingExponentialRows
end
end Q484.Local
