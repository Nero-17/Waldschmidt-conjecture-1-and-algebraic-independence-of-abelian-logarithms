import Q484.HeightFull.RankPencil

namespace Q484.Height
variable {I K L F W : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Field K] [Field L] [Field F] [Algebra K L] [Algebra F L]
    [AddCommGroup W] [Module F W]

private theorem n21TwoValues (s r : Bool → F) (c₀ c₁ : F) (hne : c₀ ≠ c₁)
    (h₀ : s false - c₀ * s true = r false - c₀ * r true)
    (h₁ : s false - c₁ * s true = r false - c₁ * r true) : s = r := by
  have diff : (c₀-c₁) * (s true-r true) = 0 := by
    calc
      _ = ((s false-c₁*s true) - (s false-c₀*s true)) -
          ((r false-c₁*r true) - (r false-c₀*r true)) := by ring
      _ = 0 := by rw [h₀,h₁,sub_self]
  have slope : s true = r true :=
    sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left (sub_ne_zero.mpr hne))
  rw [slope] at h₀
  funext i
  cases i
  · simpa only [sub_add_cancel] using congrArg (fun x : F => x + c₀ * r true) h₀
  · exact slope

/-- N21, lines 2397–2428. At the identification of the regulator in the
ordered basis (ω,η), instantiate e with the positive-rank Mordell–Weil basis,
B with the η pairing, f with log_ω, h and entries with the actual symmetric
entries, and hi with joint independence for the specified embeddings.
Use the original regulator s. Supply c₀,c₁,hne and specialize the oriented
formula at η+c₀ω and η+c₁ω to discharge h₀,h₁. For supersingular reduction
this requires the separate applicability check of SW §4.3. For the other
types use the definition from (4.4). Recheck both calls in N21 before using
the resulting exceptional parameter. -/
theorem n21TwoSpecializations
    (e : Module.Basis I F W) (B : LinearMap.BilinForm F W)
    (f : W →ₗ[F] F) (h : Sym2 I → F)
    (entries : ∀ i j, B (e i) (e j) = h s(i,j))
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (f (e i)))
      (fun z => algebraMap F L (h z))))
    (s : Bool → F) (c₀ c₁ : F) (hne : c₀ ≠ c₁) :
    let M := LinearMap.BilinForm.toMatrix e B
    let v := fun i => f (e i)
    s false - c₀ * s true = (M + c₀ • Matrix.vecMulVec v v).det →
    s false - c₁ * s true = (M + c₁ • Matrix.vecMulVec v v).det →
    s = (fun i : Bool => if i then -dotProduct v (M.adjugate.mulVec v) else M.det) ∧
    (∀ c : F, s false - c * s true = (M + c • Matrix.vecMulVec v v).det) ∧
    AlgebraicIndependent K (fun i => algebraMap F L (s i)) ∧
    s true ≠ 0 ∧ Transcendental K (algebraMap F L (s false / s true)) ∧
    (∀ c : F, ¬ (B + c • f.smulRight f).Nondegenerate ↔ c = s false / s true) ∧
    ∃! c : F, ¬ (B + c • f.smulRight f).Nondegenerate := by
  intro M v h₀ h₁
  let r := fun i : Bool => if i then -dotProduct v (M.adjugate.mulVec v) else M.det
  obtain ⟨pencil,ind,tr,deg⟩ := sw_pencil_of_joint e B f h entries hi
  have canonical := (pencil r).mpr rfl
  have eq : s = r := n21TwoValues s r c₀ c₁ hne
    (h₀.trans (canonical c₀).symm) (h₁.trans (canonical c₁).symm)
  have hs : AlgebraicIndependent K (fun i => algebraMap F L (s i)) := by
    rw [eq]
    exact ind
  have nz : s true ≠ 0 := by
    intro hz
    have ht := hs.transcendental true
    simp only [hz,map_zero] at ht
    exact ht (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic
  have unique (c : F) :
      ¬ (B + c • f.smulRight f).Nondegenerate ↔ c = s false / s true := by
    rw [eq]
    exact deg c
  refine ⟨eq,(pencil s).mpr eq,hs,nz,?_,unique,s false / s true,?_,?_⟩
  · rw [eq]
    exact tr
  · exact (unique _).mpr rfl
  · exact fun c hc => (unique c).mp hc

#print axioms n21TwoSpecializations
end Q484.Height
