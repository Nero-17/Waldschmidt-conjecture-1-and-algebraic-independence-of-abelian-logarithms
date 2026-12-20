import Q484.JointCrystal.ManyArithmeticExtension
import Q484.JointCrystal.ManyArithmeticOrbitMatrix
import Q484.SingleCrystal.ModelRoundMask
import Q484.Criterion.SlicePosition
open Q484.SingleCrystal Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
set_option maxRecDepth 8192
namespace Q484.JointCrystal
open NumberField IsDedekindDomain Q484.CrystalFull Q484.Crystal Q484.Smooth Q484.Tensor Q484.Quant Q484.Scales Filter Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 6500000 in
theorem many_arithmetic_approx {m₀ D₀ : ℕ → ℕ} (scale : PaperScale m₀ D₀) {k : ℕ} (hk : 0 < k)
    (gridExp a l e g : ℕ) (S : Type) [Fintype S] [DecidableEq S] :
    ∀ᶠ n in atTop, let m := m₀ n; let U := auxU k m; let r := m^(g+3)
    let budget := (2:ℝ)^(-((U:ℝ)^391))
    ∀ {Γ : Type} {H I₁ K F E₁ : Type} [Fintype H] [DecidableEq H] [Fintype I₁] [DecidableEq I₁]
      [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ] [IsScalarTower ℚ K F]
      [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
      (ii : K) (hi : ii^2 = -1) [DecidablePred (pairedProlongation (F := F) K)]
      (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
      (place : Ideal (RingOfIntegers K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      (N t h n₁ m₁ N₁ ℓ A ρ : ℕ),
    let bits := m₁*ℓ
    let width := Fintype.card (sliceData n₁ m₁ N₁ ℓ)
    let Rows := sliceWords m₁ ℓ × sliceEndpoint n₁ m₁ N₁ ℓ
    let Cols := sliceEndpoint n₁ m₁ N₁ ℓ
    let ι := Fin A × (I₁ × H)
    ∀
      (hK : Module.finrank ℚ K ≤ m ^ a) (hN : N ≤ m ^ l) (hF : Module.finrank K F ≤ N ^ e)
      (hbits : bits ≤ U) (ht : t ≤ U^100) (hgrid : t*((0+1)*(2*h+1))+1 ≤ m^gridExp)
      (hw : width ≤ 2^U) (hι : Fintype.card ι + Fintype.card (Fin ρ) ≤ 2^(2*U)),
    let V := Ideal (RingOfIntegers F)
    let G := Option (Letter S) → Fin (t*((0+1)*(2*h+1))+1)
    let places := primesOverFinset place (RingOfIntegers F)
    ∀ [Nonempty ↥places] (read : Rows → Cols → E₁ →L[ℂ] ℂ)
      (Y₀ : V → (F →ₐ[ℚ] ℂ) → Words S h → E₁) 
      (conj : ∀ v ∈ places, ∀ (φ : F →ₐ[K] ℂ) a b w,
        read a b (Y₀ v (conjEmbedding (φ.restrictScalars ℚ)) w) =
          star (read a b (Y₀ v (φ.restrictScalars ℚ) w))),
    let samples := fun v (i : G) => manyWordSum i (Y₀ v)
    let L := ↥places × G × (F →ₐ[K] ℂ)
    let J := (Fin t → Rows) × (Fin t → Cols)
    let Y := fun lift : V → G → F => ∑ v ∈ places, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) K),
      τ (lift v i) • sampleTensorFrob read t (samples v i τ)
    ∀ (planar : PlanarInput Γ) (hs : 0 < bits) (hu : 40 ≤ (U:ℝ)) (hsU : (bits:ℝ) ≤ U)
      (hwidth : 0 < width) (pack : Packing bits width U A (Fintype.card I₁) (Fintype.card H) ρ)
      (entry cap price : ℝ) (hprice₀ : 0 ≤ price) (hpc : price ≤ cap) (hC : 1 ≤ cap) (hB : cap + 2 / (2:ℝ)^r ≤ entry)
      (hd : cap ≤ 2^r) (hentry : entry ≤ (2:ℝ)^(m^g))

      (B ε : ℝ) (hbnd : 1 ≤ B) (herr : 0 ≤ ε)
      (size : ∀ j : L, ∀ a b, ‖read a b (samples j.1.val j.2.1 (j.2.2.restrictScalars ℚ))‖ + ε ≤ B)
      (model : ∀ j : L, RegisterModel H I₁ n₁ m₁ N₁ ℓ A r ρ entry cap ε
        (fun a b => read a b (samples j.1.val j.2.1 (j.2.2.restrictScalars ℚ))))
,
    let family := planar.stations hs hu hsU
    let legs := (sliceEntries n₁ m₁ N₁ ℓ t).trans (groupLegs bits width t)
    let system := imageSystem family.chain width t
    let value := fun z : J → ℝ => ⨆ b, family.scale * (log ((system b).value (siteBasis bits width t)
      (fun j => (z (legs.symm j) : ℂ))) / log 2)

    ∃ c aux : ℝ, 0 ≤ c ∧ 0 ≤ aux ∧
      c + aux ≤ (bits:ℝ) + log width / log 2 + ((U:ℝ)^100)⁻¹ ∧ 1 ≤ (bits:ℝ) - 2*aux ∧
      let base := (t:ℝ) * ∑ i : Fin (bits+1), edgeExpense bits (stationAbscissa bits (U:ℝ)) (U:ℝ) c aux i.val
      0 ≤ base ∧ ∀ (lift : V → G → F), (∀ j : L, ‖j.2.2 (lift j.1.val j.2.1)‖ ≤ price) →
      ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
        let rounded := fun j => dyadicTrunc (support j) (coeff j) m
        ‖Y lift - traceVector rounded‖ ≤
          Real.sqrt (Fintype.card J) * (2 * (Fintype.card L * (price * (t * ε * B ^ t)))) + budget ∧
        Nonempty (ModelData J rounded (value rounded) base ((U:ℝ)^2)) := by
  filter_upwards [many_arithmetic_matrix scale hk 110 g 391, many_arithmetic_orbit scale hk gridExp a l e g S] with n solve card
  intro m U r budget Γ H I₁ K F E₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ii hi _ p _ _ place _ _ N t h n₁ m₁ N₁ ℓ A ρ bits width Rows Cols ι hK hN hF hbits ht hgrid hw hι
    V G places _ read Y₀ conj samples L J Y planar hs hu hsU hwidth pack entry cap price hprice₀ hpc hC hB hd hentry
    B ε hbnd herr size model family legs system value
  letI := planar.inhabitedSystems
  choose X hX exactX using fun j => many_register_exact (model j)
  obtain ⟨c,aux,hc,ha,hdim,hgap,M,P,Q,R,A₀,z,fix,hz,hr,he,upper⟩ :=
    modelRoundMask (t := t) planar hs hu hsU hwidth pack cap hC hB hd
      X exactX
  refine ⟨c,aux,hc,ha,hdim,hgap,?_⟩
  intro base
  obtain ⟨_,hend,_,_,hmono⟩ := stationAbscissa_bounds family.hs
    (le_trans (by norm_num : (8 : ℝ) ≤ 40) family.hu) family.hsU
  have hb : 0 ≤ base := edgeExpense_nonneg hc ha hend hmono
  have hD := family.bounds.1
  have hdu := family.bounds.2.trans (show (2:ℝ) ≤ U by linarith only [hu])
  refine ⟨hb,?_⟩
  intro lift hlift
  letI : Nonempty (F →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  letI : Nonempty G := by unfold G; infer_instance
  obtain ⟨_,rows,count,hdeg,overhead⟩ := card (F := F) p place N bits t h width family.scale hK hN hF hbits ht hgrid hw hι hD.le hdu
    (by change Nonempty L; unfold L; infer_instance)
  have eq := Fintype.card_congr (legs.trans ((streamEntries bits width t).trans (groupLegs bits width t)).symm)
  rw [← eq] at rows
  let X' := fun j : L => fun x : Rows × Cols => X j x.1 x.2
  obtain ⟨Z,hZ,hconj⟩ := many_matrix_extension ii hi places X'
  let proj := fun a : Rows => fun b : Cols => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Rows × Cols => ℂ) (a,b)
  let Y' := ∑ v ∈ places, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) K),
      τ (lift v i) • sampleTensorFrob proj t (Z v i τ)
  have hzconj : ∀ v ∈ places, ∀ i (φ : F →ₐ[K] ℂ) a b,
        proj a b (Z v i (conjEmbedding (φ.restrictScalars ℚ))) =
          star (proj a b (Z v i (φ.restrictScalars ℚ))) :=
    fun v hv i φ a b => hconj v hv i φ (a,b)
  have approx := many_arithmetic_frob ii hi places t read samples lift
    (fun v hv i φ a b => many_word_conj (Y₀ v) (read a b) φ i (conj v hv φ a b))
    X' hbnd herr hlift (fun j x => size j x.1 x.2) (fun j x => hX j x.1 x.2)
  have hxbound (j : L) (x : Rows × Cols) : ‖X' j x‖ ≤ B := by
    let z := read x.1 x.2 (samples j.1.val j.2.1 (j.2.2.restrictScalars ℚ))
    have hx := norm_sub_le z (z - X' j x)
    rw [sub_sub_cancel] at hx
    exact hx.trans ((add_le_add le_rfl (hX j x.1 x.2)).trans (size j x.1 x.2))
  have exactY := many_arithmetic_frob ii hi places t proj Z lift hzconj X' hbnd (le_refl 0) hlift
    (fun j x => by change ‖Z _ _ _ x‖ + 0 ≤ B; rw [hZ j,add_zero]; exact hxbound j x)
    (fun j x => by change ‖Z _ _ _ x - X' j x‖ ≤ 0; rw [hZ j,sub_self,norm_zero])
  simp only [mul_zero,zero_mul] at exactY
  have eqY := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm exactY (norm_nonneg _)))
  have dist : ‖Y lift - Y'‖ ≤ Real.sqrt (Fintype.card J) * (2 * (Fintype.card L * (price * (t * ε * B ^ t)))) := by
    unfold Y'
    rw [eqY]
    exact approx
  let Φ := ContinuousLinearMap.id ℂ ℂ
  have hker : (⊤ : Submodule ℂ ℂ) ⊓ LinearMap.ker Φ.toLinearMap < ⊤ := by
    change (⊤ : Submodule ℂ ℂ) ⊓ LinearMap.ker (LinearMap.id : ℂ →ₗ[ℂ] ℂ) < ⊤
    simp
  suffices ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
      let rounded := fun j => dyadicTrunc (support j) (coeff j) m
      ‖Y' - traceVector rounded‖ ≤ budget ∧
      ((⊤ : Submodule ℂ ℂ) ⊓ LinearMap.ker Φ.toLinearMap < ⊤ →
      ∀ y : Unit → ℂ, (∀ i, y i ∈ (⊤ : Submodule ℂ ℂ)) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖(0 : ℂ) - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
        Nonempty (ModelData J rounded (value rounded) base ((U:ℝ)^2))) by
    obtain ⟨s,c₀,hs₀,hc₀⟩ := this
    exact ⟨s,c₀,(norm_sub_le_norm_sub_add_norm_sub _ Y' _).trans (add_le_add dist hs₀),hc₀ hker (fun _ => 0) (by simp) (by simp) (by simp)⟩
  refine solve ii hi places t bits width proj Z lift hzconj z
    (sliceWord n₁ m₁ N₁ ℓ) (sliceInput n₁ m₁ N₁ ℓ) (sliceOutput n₁ m₁ N₁ ℓ) M P Q R A₀ (fun j x => (he j x).trans (congrFun (hZ j) x).symm) ⊤ Φ (fun _ : Unit => (0:ℂ)) legs
    (fun b => (system b).value _) (fun b n => (system b).value _)
    (fun b => (system b).power _) (fun b => (system b).siteSum _ _) (fun b n k => (system b).siteSum _ _)
    family.scale base ((U:ℝ)^2) hD hb overhead value (fun _ => rfl) entry
    (hC.trans ((le_add_of_nonneg_right (by positivity)).trans hB)) ?_ ?_ rows count hentry hdeg
    (fun b => (system b).nonneg _) entryMask fix (.inl false) (.inl true) rfl rfl
    (fun u i => (slicePosition_group n₁ m₁ N₁ ℓ t u i).2.2)
    (fun u i => (slicePosition_group n₁ m₁ N₁ ℓ t u i).1)
    (fun u i => (slicePosition_group n₁ m₁ N₁ ℓ t u i).2.1)
    (fun _ _ _ _ _ => upper)
  · rintro (j|j)
    · exact (add_le_add ((hlift j).trans hpc) le_rfl).trans hB
    · exact hz j
  · rintro (j|j)
    · exact (hlift j).trans (hpc.trans hd)
    · exact hr j

end Q484.JointCrystal







