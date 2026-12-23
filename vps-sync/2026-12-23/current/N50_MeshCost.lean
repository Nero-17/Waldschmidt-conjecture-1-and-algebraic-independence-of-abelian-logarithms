import N50_Mesh
import N50_Pattern
import N50_Count
import Q484.Spectral.SweepNegligible

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real Finset Filter
open scoped Classical Topology
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section

def n50Charge (r : ℕ) (T : ℝ) (R : ℕ) :=
  T * (log (((R : ℝ)^3 + 1) ^ (3 * R^r)) / log 2)

theorem n50_charge_limit (r : ℕ) (T : ℝ) :
    Tendsto (fun R : ℕ => n50Charge r T R / (R : ℝ)^(r+2)) atTop (𝓝 0) := by
  have h := ((sweep_patterns_negligible r).div_const (log 2)).const_mul T
  simp only [zero_div,mul_zero] at h
  convert h using 1
  ext R
  unfold n50Charge
  ring

theorem n50_charge_bound (r R : ℕ) (T : ℝ) (ht : 0 ≤ T) (hR : 2 ≤ R) :
    n50Charge r T R ≤ T * (3 * (R:ℝ)^r * (4 * log R) / log 2) := by
  have hr : 2 ≤ (R:ℝ) := by exact_mod_cast hR
  have h1 : 1 ≤ (R:ℝ)^3 := one_le_pow₀ (by linarith)
  have hub : (R:ℝ)^3 + 1 ≤ (R:ℝ)^4 := by
    rw [pow_succ _ 3]
    nlinarith
  unfold n50Charge
  rw [log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ ht
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlog := log_le_log (by positivity) hub
  rw [log_pow] at hlog
  norm_num at hlog
  exact hlog

private theorem n50_tree {S : Type} [Fintype S] [Nonempty S] (p : S → ℝ × ℝ) :
    ∃ T, TreeSpan p Set.univ T := by
  suffices ∀ s : Finset S, s.Nonempty → ∃ T, TreeSpan p (s : Set S) T by
    simpa using this univ univ_nonempty
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha⟩ := hs
      obtain ⟨T,ht⟩ := ih ⟨a,ha⟩
      rw [Finset.coe_insert]
      exact ⟨_,ht.step (a := a) (b := b) ha hb⟩
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simpa using (show ∃ T, TreeSpan p {b} T from ⟨_,.root b⟩)

/-- The mesh, tree and mass constant do not depend on the network size. -/
theorem n50_fixed_mesh {r : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (sites : J → Finset (Fin r)) (m : J → ℕ)
    (hs : ∀ R j, (P R j).sites = sites j) (hm : ∀ R j, (P R j).m = m j)
    (hne : ∀ j, (sites j).Nonempty) (g : Fin r → ℝ) (hg : Function.Injective g)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (δ : ℝ) (hδ : 0 < δ) :
    let mesh := sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ
    ∃ (T C : ℝ) (star : J → Fin r), TreeSpan (fun i : ↥mesh => i.val) Set.univ T ∧
      0 ≤ C ∧ Tendsto (fun R : ℕ => n50Charge r T R / (R : ℝ)^(r+2)) atTop (𝓝 0) ∧
      ∀ R : ℕ, 0 < R →
        (∑ y : ↥(latticeLocations (P R)), log (Fintype.card (latticeBoundaryAlphabet (P R) y)) /
          log 2) ≤ C * (R:ℝ)^(r+2) ∧
        ∀ h : Fin r → ℝ, (∀ i j, g i < g j ↔ h i < h j) →
          ∀ c : PortChoice (P R) h, c.star = star := by
  intro mesh
  obtain ⟨_,star,C,hC,allR⟩ := n50_mesh P sites m hs hm hne g hg x origin δ hδ
  letI : Nonempty ↥mesh := (sweepMesh_nonempty (by positivity :
    0 ≤ ‖origin‖ + ∑ j, ‖x j‖) hδ).to_subtype
  obtain ⟨T,tree⟩ := n50_tree (fun i : ↥mesh => i.val)
  refine ⟨T,C,star,tree,hC,n50_charge_limit r T,?_⟩
  intro R hR
  obtain ⟨_,_,mass,ch⟩ := allR R hR
  rw [(n50_counts r R hR).2,Nat.cast_pow] at mass
  refine ⟨mass,?_⟩
  intro h hh
  obtain ⟨_,_,unique,_⟩ := ch h hh
  exact unique

private theorem n50_move (extension : atg33Placement25) (comparison : atg34Comparison25)
    {I S : Type} [Fintype I] [Fintype S] (p : I → ℝ × ℝ) (x : S → ℝ × ℝ)
    (snap : I → S) (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    {B loss : ℝ} (hB : 0 ≤ B) (hl : 0 ≤ loss)
    (travel : ∑ i, cartesianLength (p i) (x (snap i)) *
      (log (Fintype.card (D i)) / log 2) ≤ loss)
    (bound : geodesicLogBound p D V B) :
    geodesicCostBound x (incidenceBasis snap D) (incidenceTensor snap D V) (B + loss) := by
  have hn := add_nonneg hB hl
  apply (geodesicLogBound_iff _ _ _ hn).mp
  apply (eraseAuxiliary1631 extension comparison x snap D V hn).mpr
  apply (geodesicLogBound_iff _ _ _ hn).mpr
  intro T ht geo y hy
  have ord : T.ordinary := ht.1
  by_cases hv : V = 0
  · rw [hv,ord.zero]
    exact hn
  obtain ⟨f,hf,short⟩ := u28_extend_geodesic comparison ht geo (x ∘ snap) y hy
  rw [← hf]
  refine (ord.transport I (f ∘ p) (f ∘ (x ∘ snap)) D V hv).trans (add_le_add
    ((geodesicLogBound_iff _ _ _ hB).mp bound T ht geo (f ∘ p) (fun _ _ => short _ _)) ?_)
  refine le_trans (sum_le_sum ?_) travel
  intro i _
  apply mul_le_mul_of_nonneg_right (short (p i) (x (snap i)))
  apply div_nonneg _ (log_nonneg (by norm_num))
  rcases isEmpty_or_nonempty (D i) with h|h
  · simp
  exact log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card (D i) from Fintype.card_pos))

private theorem n50_mesh_sum (extension : atg33Placement25) (comparison : atg34Comparison25)
    {I S : Type} [Fintype I] [Fintype S] (p : I → ℝ × ℝ) (x : S → ℝ × ℝ)
    (snap : I → S) (D : I → Type) [∀ i, Fintype (D i)]
    {r R : ℕ} {l u B loss T : ℝ} (tree : TreeSpan x Set.univ T)
    (V : GridProfile r R l u → (∀ i, D i) → ℂ)
    (hR : 0 < R) (hl : 0 ≤ l) (hu : 0 ≤ u) (hB : 0 ≤ B) (hloss : 0 ≤ loss)
    (travel : ∑ i, cartesianLength (p i) (x (snap i)) *
      (log (Fintype.card (D i)) / log 2) ≤ loss)
    (bound : ∀ t, geodesicLogBound p D (V t) B) :
    geodesicCostBound x (incidenceBasis snap D)
      (∑ t, incidenceTensor snap D (V t)) (B + loss + n50Charge r T R) := by
  obtain ⟨w,hw⟩ := sweepProfiles_nonempty (C := Fin r → Fin R) (I := Fin (R^3)) hl hu
  letI : Nonempty (GridProfile r R l u) := ⟨⟨w,hw⟩⟩
  have sum := u28_copy extension comparison x (Function.Embedding.refl S) x (fun _ => rfl)
    tree (incidenceBasis snap D) (fun t => incidenceTensor snap D (V t))
    (fun _ => B + loss) (fun _ => add_nonneg hB hloss)
    (fun t => n50_move extension comparison p x snap D (V t) hB hloss travel (bound t))
  rw [Finset.sup'_const] at sum
  intro A hA geo y hy
  refine (sum A hA geo y hy).trans (add_le_add le_rfl ?_)
  apply mul_le_mul_of_nonneg_left _ tree.nonneg
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ) < 2)).le
  apply log_le_log (by exact_mod_cast Fintype.card_pos (α := GridProfile r R l u))
  exact_mod_cast (n50_count r R l u hR).1

theorem n50_mesh_cost {r R n : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
    (e : Fin (R * R^(r+2)) ≃ (Fin r → Fin R) × Fin (R^3))
    (E Z G : CellArray c ℝ) (b q : ℕ) (ε l u : ℝ) (hR : 0 < R)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    {U : Type} [Fintype U] (p : Fin r → ℝ × ℝ) (o : Fin r)
    (j : Fin r ↪ U) (x : U → ℝ × ℝ) (hj : ∀ i, x (j i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (hz : geodesicLogBound p (latticeSiteAlphabet P) (latticeCellArray c Z) M)
    (origin : ℝ × ℝ) {δ T C₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ C₀)
    (meshTree : TreeSpan (fun i : ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) => i.val)
      Set.univ T)
    (mass : (∑ y : ↥(latticeLocations P), log (Fintype.card (latticeBoundaryAlphabet P y)) /
          log 2) ≤ C₀ * (R:ℝ)^(r+2)) :
    let N := R^(r+2)
    let C := ∑ a, ((P a).sites.card : ℝ) * r * Real.logb 2 (P a).m
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C
    Tendsto rate atTop atTop ∧
    ∃ w : latticeDraw c seq, (∀ x y,
      ((latticeKeptValue c seq e E Z G l u w x y : ℝ) : ℂ) =
        (∑ t : GridProfile r R l u, ∑ i : latticeFillings (chamberPorts P c),
          (latticeSignedCoeff (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
            (latticeSignBits c seq w) x y i : ℂ) *
          ∏ o, latticeProfileCell c E Z G l u t i o) ∧
      ∃ p z : ℤ,
      latticeRawContraction (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
        (latticeSignBits c seq w) y x =
        ((latticeKeptValue c seq e E Z G l u w x y +
          2 ^ ⌈(u*q-(1-u)*b) * ((R*N : ℕ) : ℝ)⌉₊ * (p : ℝ) +
          (z : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
      |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-(rate R) * N)) ∧
    let snap := latticeMeshMap P p origin hR hδ
    let D := latticeBoundaryAlphabet P
    let V := fun t => profileAtChecks c seq e E Z G l u w t
    let W := ∑ t, incidenceTensor snap D (V t)
    let A := siteDiameter p * (log (Fintype.card (∀ i, latticeSiteAlphabet P i)) / log 2)
    let loss := 2 * δ * (C₀ * (R:ℝ)^(r+2))
    (∀ z, W (incidenceEquiv snap D z) =
      (latticeKeptValue c seq e E Z G l u w ((latticeLocalOutputs c).symm z).1
        ((latticeLocalOutputs c).symm z).2 : ℂ)) ∧
    (∀ {a : Fin r → ℝ} (d : PortChoice P a),
      Function.Bijective (fun z : {z // latticeMeshExact c seq w
        (latticeSignBits c seq w) snap z ≠ 0} => (latticeMeshEquiv d snap z.val).2)) ∧
    (∑ y, cartesianLength (latticePhysical P p origin y) (snap y).val *
      (log (Fintype.card (D y)) / log 2)) ≤ loss ∧
    (∀ d : ℝ × ℝ, |d.1| ≤ 1 → |d.2| ≤ 1 →
      |(∑ y, sweepProjection d (latticePhysical P p origin y) *
        (log (Fintype.card (D y)) / log 2)) -
        ∑ y, sweepProjection d (snap y).val * (log (Fintype.card (D y)) / log 2)| ≤ loss) ∧
    ∀ B : ℝ, 0 ≤ B →
      (∀ t : GridProfile r R l u, (N : ℝ) *
        (M + (l+u)*A + L*patternEntropy (gridCorrection r R l u t)) ≤ B) →
      geodesicCostBound (fun i : ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) => i.val)
        (incidenceBasis snap D) W (B + loss + n50Charge r T R) := by
  intro N C rate
  obtain ⟨ht,w,hw,patterns⟩ := n50_pattern c seq ord e E Z G b q ε l u hR split he hq hu hl
    hZ hG extension comparison p o j x hj tree hM hz origin
  refine ⟨ht,w,hw,?_⟩
  intro snap D V W A loss
  have bits (y : ↥(latticeLocations P)) : 0 ≤ log (Fintype.card (D y)) / log 2 := by
    letI : Nonempty (D y) := ⟨fun _ _ _ _ => 0⟩
    exact div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card (D y)
      from Fintype.card_pos))) (log_nonneg (by norm_num))
  have travel := (latticeMeshMap_transport P p origin hR hδ
    (fun y => log (Fintype.card (D y)) / log 2) bits).trans
      (mul_le_mul_of_nonneg_left mass (by positivity))
  refine ⟨?_,fun d => latticeMeshProjection c d seq w (latticeSignBits c seq w) snap,
    travel,?_,?_⟩
  · intro z
    simp only [W,Finset.sum_apply,incidenceTensor,Equiv.symm_apply_apply]
    exact latticeProfileTensor_sum c seq e E Z G l u w _ _
  · intro d hd hd'
    exact (sweepMesh_flux hδ univ (latticePhysical P p origin)
      (fun y => log (Fintype.card (D y)) / log 2) bits d hd hd').trans
        (mul_le_mul_of_nonneg_left mass (by positivity))
  intro B hB major
  have he0 : 0 ≤ ε := by rw [← he]; positivity
  have hl0 : 0 ≤ l := le_trans (div_nonneg (log_nonneg (by linarith))
    (log_nonneg (by norm_num))) hl.le
  have hu0 : 0 ≤ u := le_trans (div_nonneg (Nat.cast_nonneg _) (by positivity)) hu.le
  have hloss : 0 ≤ loss := mul_nonneg (mul_nonneg (by norm_num) hδ.le)
    (mul_nonneg hc (pow_nonneg (Nat.cast_nonneg R) _))
  have bound : ∀ t, geodesicLogBound (latticePhysical P p origin) D (V t) B := by
    intro t
    exact fun F hF geo y hy => ((patterns t).2.2.1 F hF geo y hy).trans
      (WithBot.coe_le_coe.mpr (major t))
  have moved := n50_mesh_sum extension comparison (latticePhysical P p origin)
    (fun i : ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) => i.val) snap D meshTree V
    hR hl0 hu0 hB hloss travel bound
  -- The generic mesh uses classical equality on the source. The concrete lattice
  -- induces a different enumeration of each fibre, with the same tensor W.
  have transport (a b : ∀ i, Fintype (incidenceBasis snap D i)) :
      @geodesicCostBound ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) inferInstance (fun i : ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) => i.val)
        (incidenceBasis snap D) a W (B + loss + n50Charge r T R) →
      @geodesicCostBound ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) inferInstance (fun i : ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) => i.val)
        (incidenceBasis snap D) b W (B + loss + n50Charge r T R) := by
    have hab : a = b := funext fun i => Subsingleton.elim (a i) (b i)
    subst b
    exact id
  exact transport _ _ moved

end
#print axioms n50_fixed_mesh
#print axioms n50_mesh_cost
end Q484.Spectral
