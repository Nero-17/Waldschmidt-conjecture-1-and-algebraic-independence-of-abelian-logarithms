import Q484.JointCrystal.Entry75JinAtomicSizes
import Q484.JointCrystal.Entry75JinSlots
import Q484.SignedFull.DirectFinalJetFieldMass
import Q484.Crystal.ColumnCount
namespace Q484.HeightGrid
open Q484.Katz
open Q484.Height Q484.CompareFull Q484.Corners Q484.Compression Q484.General Q484.TraceNext
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
open Q484.JointCrystal Q484.CrystalFull
open Q484.Scales Q484.Upper Filter
set_option backward.isDefEq.respectTransparency true

theorem jinOldSlot_injective {I J : Type} (ι κ : Type) :
    Function.Injective (jinOldSlot (I:=I) (J:=J) ι κ) := by
  rintro ((⟨i,a⟩|j)|i) ((⟨i',a'⟩|j')|i') <;> simp [jinOldSlot]

theorem jinSlot_count {I J ι κ : Type} [Fintype I] [Fintype J] [Fintype (Col ι κ)]
    {d : ℕ} (ix : Fin d ≃ Col ι κ) :
    Fintype.card (MarkParam (I ⊕ Option (Col ι κ)) J) =
    Fintype.card (MarkParam I J) + 3*(d+1) := by
  have he := (Fintype.card_congr ix).symm
  simp only [MarkParam,MarkIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,he,Fintype.card_fin]
  omega

theorem jinSlot_clear {I J F : Type} [Field F] [NumberField F] (ι κ : Type)
    {E : Ideal (𝓞 F)} {p : MvPolynomial (MarkParam I J) F} (h : gridIdealClear E p) :
    gridIdealClear E (rename (jinOldSlot ι κ) p) := by
  intro m a ha
  by_cases hz : (rename (jinOldSlot ι κ) p).coeff m = 0
  · exact ⟨0,by simp [hz]⟩
  obtain ⟨k,rfl,_⟩ := coeff_rename_ne_zero _ _ _ hz
  rw [coeff_rename_mapDomain _ (jinOldSlot_injective ι κ)]
  exact h k a ha

theorem entry75JinAtomicSlots {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) :
    ∀ᶠ i in atTop,
    let m₀ := seq i
    let N := m₀ ^ k
    let β := Fin ⌈X m₀^3⌉₊
    let R := smoothR m₀
    let J := m₀ * ⌈R⌉₊^(k+65)
    let J₁ := jetOrder m₀
    let full := collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)
    let archR := (m₀:ℝ)*R^44
    ∀ [NeZero N] [Nonempty β] {F I : Type} [Group I] [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    [Nonempty (↥(primesOverFinset place (𝓞 F)))]
    (fw : complexBallApproximation F)
    (hr : 2 ≤ R) (c : ℕ) (costU recv arch : ℝ)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)] [Fintype (BoundedFrequency d m₀)]
    (row col : J₀ → I₀)
    {Atom Term : Type}
    (support : BoundedFrequency d m₀ → (Fin d → ℕ) → Finset Term)
    (coeff : BoundedFrequency d m₀ → (Fin d → ℕ) → Term → F)
    (words : BoundedFrequency d m₀ → (Fin d → ℕ) → Term → List Atom)
    (pure : I → Atom → F)
    (approx : I → Atom → MvPolynomial (MarkParam I₀ J₀) F)
    (polyCost polyRecv polyArch : ℝ)
    (hv : 0 ≤ recvHeight) (P M : ℝ) (hP : 0 ≤ P) (hM : 0 ≤ M) (h44 : archR ≤ M)
    (hsize : recv ≤ M) (hbc : recvHeight + R^192 ≤ M)
    (cutoff : ℕ) (D E : Ideal (𝓞 F)) (r d₀ : ℕ)
    (n : ℕ) (hn : 0 < n) (hnD : (n : 𝓞 F) ∈ D * E^r)
    (hc : ∀ u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, IdealClears D (coeff u k t))
    (hp : ∀ y w, gridIdealClear E (approx y w))
    (hl : ∀ u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, (words u k t).length ≤ r)
    (hd : r * d₀ ≤ cutoff + J)
    (Mass Cap g : ℝ) (hm : 1 ≤ Mass) (hh : 0 ≤ Cap) (hg : 0 ≤ g)
    (ha : ∀ (τ : F →ₐ[ℚ] ℂ) y w, (approx y w).totalDegree ≤ d₀ ∧ nodeMass τ 1 (approx y w) ≤ Mass)
    (ht : ∀ (τ : F →ₐ[ℚ] ℂ) u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, ‖τ (coeff u k t)‖ ≤ Cap)
    (hmass : ∀ u k, (∑ j, k j) ≤ J → ((support u k).card : ℝ) * (Cap * Mass^r) ≤ Real.exp g)
    (sample : Finset I) (p Bp : ℕ)
    (hs : sample.Nonempty) (hs' : p^2 ≤ sample.card) (hR : R^31 ≤ (p:ℝ))
    (height polyHeight : ℝ) (hheight : 0 ≤ height) (hvP : 0 ≤ polyHeight)
    (hnum : (n:ℝ) ≤ (2:ℝ)^polyHeight)
    (hcostP : normalizedLogNorm (D * E^r) + g ≤ height)
    (hBp : ballThreshold F + sample.card * height ≤ Bp * Real.log 2)
    (hcst : (Bp + (height / Real.log 2 + polyHeight)) * Real.log 2 ≤ polyCost)
    (hrecvP : (Bp : ℝ) ≤ polyRecv) (hrP : polyHeight ≤ polyRecv)
    (harchP : g / Real.log 2 ≤ polyArch)
    (B : ℕ) (bad : FinitePlace F → Finset I)
    (bad' : InfinitePlace F → Finset I) (H : ℝ) (b : FinitePlace F → ℝ)
    (aa : InfinitePlace F → ℝ) (A Hbudget rawHeight aMax : ℝ),


    (∀ l (x : I), (sample.filter fun y => x+y ∈ bad l).card ≤ c) →
    (∀ l (x : I), (sample.filter fun y => x+y ∈ bad' l).card ≤ c) →
    0 ≤ H → ballThreshold F + sample.card * H ≤ B * Real.log 2 →
    (∀ i, ∃ (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ a v) ∧
      (∀ v : FinitePlace F, jinPureBounds support coeff words (pure i) J v (Real.exp (f v)) false) ∧
      (∀ v : InfinitePlace F, jinPureBounds support coeff words (pure i) J (fun z => ‖v.embedding z‖) (Real.exp (a v)) true) ∧
      ∀ s, coefficientCost s f a ≤ H) →
    (∀ (v : FinitePlace F) i, i ∉ bad v → jinPureBounds support coeff words (pure i) J v ((2:ℝ)^b v) false) →
    (∀ (v : InfinitePlace F) i, i ∉ bad' v → jinPureBounds support coeff words (pure i) J (fun z => ‖v.embedding z‖) ((2:ℝ)^aa v) true) →

    0 ≤ A → 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A →
    (∀ w, 0 ≤ b w) → (∀ w, 0 ≤ aa w) →
    (∀ s, coefficientCost s b aa ≤ Hbudget) →
    (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q rawHeight (FinitePlace.mk (vPrime (NeZero.ne place) v))) →
    (∀ v, aa v ≤ aMax) →
    (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ costU →
    max ((2 : ℝ)^B) ((2 : ℝ)^rawHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv →
    (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch →
    let a := fun u y k => entry77Expand (support u k) (coeff u k) (words u k) (pure y)
    let W := ↥(primesOverFinset place (𝓞 F))
    let Y := JetIndex d J × I
    let K := receiveField F q place
    let σ := fun v : W => algebraMap F (K v)
    let raw := fun u => productJet J (a u)
    ∀ {A : Type} [Field A] [CharZero A] (incl : ∀ v : W, A →+* K v) (z : MarkParam I₀ J₀ → A) (shift : W → Equiv.Perm I)
      (except : W → (BoundedFrequency d m₀) → Finset I),
    ∀ {ι κ : Type} (ix : Fin d ≃ Q484.Crystal.Col ι κ)
    [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex ι κ → A) (B₀ : Matrix (Fin 2) (Fin 2) A)
    (c₁ c₂ : Cross ι κ A) {width : ℕ} (y₀ : Node ι κ width)
    (hb : B₀.det = 1)
    (hrd : k = 2 * degreeBound p),
    let slots := jinDirectionSlot (ι:=ι) (κ:=κ) I₀ J₀
    let znew := jinSlots z (jinDirectionPoint p mp B₀ c₁ c₂ y₀)
    let poly := fun u y k => entry77Expand (support u k) (C ∘ coeff u k) (words u k)
      (fun a => rename (jinOldSlot ι κ) (approx y a))
    let x := fun v => incl v ∘ z
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    ∀ (deleted : ℕ), (∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) →
    ∀ (δ : ℝ), 0 ≤ δ → (2:ℝ)^recvHeight * δ ≤ (2:ℝ)^(-40*P) →
    (∀ v u k, (∑ i, k i) ≤ J → ∀ t ∈ support u k, ‖σ v (coeff u k t)‖ ≤ (2:ℝ)^recvHeight) →
    (∀ v u y, y ∉ except v u → ∀ w, localPair 1 δ (σ v (pure y w))
      (eval (x v) (MvPolynomial.map (σ v) (approx (shift v y) w)))) →
    let D := cutoff + J
    let archT := (2:ℝ)^polyArch
    let costT := 2 * polyCost
    ∃ T : Matrix Y Y F, ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * ((0:ℕ):ℝ)) ∧
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archU := (2:ℝ)^arch
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y F, ∃ lift : W → (BoundedFrequency d m₀) → Matrix Y Y F,
    let repl : W → (BoundedFrequency d m₀) → Matrix Y Y (MvPolynomial (MarkParam (I₀ ⊕ Option (Col ι κ)) J₀) F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial (MarkParam (I₀ ⊕ Option (Col ι κ)) J₀) F) + (lift v u).map C
    let family : F → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (2 * (c:ℝ) + 2 * ((0:ℕ):ℝ))) ∧
    (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    jointEnvelope (fun z => ∃ u i j, (raw u * U) i j = z) costU ∧
    ∃ E : Ideal (𝓞 F), ∀
    (labels : (↥(allSelections (Fin (k)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype labels)] [DecidableEq (Subtype labels)]
    (χ : (Fin (k) × β) → I → I →* Fˣ) (ζ : F) (phase : (Fin (k) × β) → I → Fin d → ZMod N)
    ,
    let dataW := jinDirectionData ix slots k F
    let receiving := receivingJet p mp B₀ c₁ c₂ y₀ = pureCoordinates (2 * degreeBound p) (jetDirection ι κ A)
    ∀
    (Z : SingleAlphabet (Fin (k) × β) d m₀ → Matrix (Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (k) × β → I)) × (Fin (k) × β → JetIndex d J))) (Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (k) × β → I)) × (Fin (k) × β → JetIndex d J))) F)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m₀ J₁) (Subtype labels) (fun _ u => raw u * U)
      (jetRight χ phase full J₁ J (movingDirection β
        (fun v => pureCoordinates (k) (Q484.JointCrystal.jetDirection ι κ F ∘ ix) v)) ζ labels m₀) l)

    (hphase : ∀ s, Function.Bijective (phase s))
    (hroot : ζ ^ N = 1) (hχ : ∀ s, Function.Injective (χ s)),
    let small := Real.log ((Fintype.card (Fin k × β → I) * (J₁ + full.card * (m₀-1)).factorial : ℕ) : ℝ) / Real.log 2
    (∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤ costU +
        Real.log ((Fintype.card (Fin k × β → I) * (J₁ + full.card * (m₀-1)).factorial : ℕ) : ℝ) ∧
      (∀ s i j, IdealClears D (Z s i j)) ∧
      ∀ s (τ : F →+* ℂ) i j, ‖τ (Z s i j)‖ ≤ (2:ℝ)^(max (max arch archR) 0)) ∧
    let cost := costU + (costT + costLift + Real.log 2)
    let B := (Fintype.card Y:ℝ) * (((D:ℝ)+1)^Fintype.card (MarkParam (I₀ ⊕ Option (Col ι κ)) J₀) * (archT + archLift))
    let T := J₁ + full.card * (m₀-1)
    let n := Fintype.card (Fin (k) × β → I) * (dataW.denominator)^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 F)}
    let letters := fun w => modelReplacement labels full m₀ J₁ J (fun _ => repl w)
      dataW.coeff χ ζ phase
    let deg := max D ((J₁ + full.card*(m₀-1))*dataW.degree)
    let b : ℝ := max 1 (dataW.mass * ((deg+1:ℕ):ℝ)^dataW.degree)
    let right := (1 + Fintype.card ↥(allSelections (Fin (k)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (k)) (β × Fin d))ᶜ) ⊕ (Fin (k) → β)) : ℝ) *
          b * (1 + J : ℝ)^Fintype.card (Fin (k) × β)) ^ (J₁ + full.card * (m₀-1))
    let Y := Subtype labels × ((RetainedBox full m₀ J₁ × (Fin (k) × β → I)) × (Fin (k) × β → JetIndex d J))
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log (dataW.denominator : ℝ)) ∧
    (∀ w l i j, (letters w l i j).totalDegree ≤ deg) ∧
    (∀ w l i j, gridIdealClear den (letters w l i j)) ∧
    (∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (letters w l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam (I₀ ⊕ Option (Col ι κ)) J₀) deg * max (B * ((deg+1:ℕ):ℝ)^D) right)) ∧
    (∀ w l i j, ‖σ w (Z l i j)‖ ≤ (2:ℝ)^M) ∧
    (receiving → ∀ w l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ w (Z l i j))
      (eval (incl w ∘ znew) (MvPolynomial.map (σ w) (letters w l i j)))) := by
  filter_upwards [entry75JinAtomicSizes scale hk hdim] with i sizes
  intro m₀ N β R J J₁ full archR _ _ F I _ _ _ _ _ _ _ Base _ _ _ q _ place _ _ recvHeight _ fw hr c costU recv arch
  intro I₀ J₀ _ _ _ _ _ _ _ _ row col Atom Term support coeff words pure approx polyCost polyRecv polyArch hv P M hP hM h44 hsize hbc
  intro cutoff D E r d₀ n hn hnD hc hp hl hd Mass Cap g hm hh hg ha ht hmass sample p Bp hs hs' hR
  intro height polyHeight hheight hvP hnum hcostP hBp hcst hrecvP hrP harchP B bad bad' H b aa A Hbudget rawHeight aMax
  intro hf hi hH hB env fin inf hA hcount hb ha₀ hcost hrecv hmax hcu hrec har
  intro a W Y K σ raw A₁ _ _ incl z shift except ι κ ix _ _ p₁ mp B₀ c₁ c₂ width y₀ hdet hrd slots znew poly x op mask e m deleted hbad δ hd₀ price hc₀ cut
  letI := colFintype (I₀ ⊕ Option (Col ι κ)) J₀
  let approx' := fun i w => rename (jinOldSlot ι κ) (approx i w)
  have ha' (τ : F →ₐ[ℚ] ℂ) y w :
      (approx' y w).totalDegree ≤ d₀ ∧ nodeMass τ 1 (approx' y w) ≤ Mass := by
    refine ⟨(totalDegree_rename_le _ _).trans (ha τ y w).1,?_⟩
    unfold approx'
    rw [Q484.Signed.Direct.jetNodeRename τ _ (jinOldSlot_injective ι κ)]
    exact (ha τ y w).2
  have source := sizes q place recvHeight fw hr c costU recv arch
    (I₀:=I₀ ⊕ Option (Col ι κ)) (Sum.inl ∘ row) (Sum.inl ∘ col)
    support coeff words pure approx' polyCost polyRecv polyArch hv P M hP hM h44 hsize hbc
    cutoff D E r d₀ n hn hnD hc (fun y w => jinSlot_clear ι κ (hp y w)) hl hd Mass Cap g hm hh hg ha' ht hmass sample p Bp hs hs' hR
    height polyHeight hheight hvP hnum hcostP hBp hcst hrecvP hrP harchP B bad bad' H b aa A Hbudget rawHeight aMax
    hf hi hH hB env fin inf hA hcount hb ha₀ hcost hrecv hmax hcu hrec har
    incl znew shift except deleted hbad δ hd₀ price hc₀
    (fun v u y hy w => by
      dsimp only [approx',znew]
      rw [jinSlots_eval]
      exact cut v u y hy w)
  obtain ⟨T,hT,U,lift,hu,hlift,harch,henv,E₁,letters⟩ := source
  refine ⟨T,hT,U,lift,hu,hlift,harch,henv,E₁,?_⟩
  intro labels _ _ χ ζ phase
  exact letters labels χ ζ phase ix slots p₁ mp B₀ c₁ c₂ y₀ hdet (jinSlots_direction z _) hrd
#print axioms entry75JinAtomicSlots
end Q484.HeightGrid
