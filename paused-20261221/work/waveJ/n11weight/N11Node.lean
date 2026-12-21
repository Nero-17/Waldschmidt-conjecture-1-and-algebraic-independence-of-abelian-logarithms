import Q484.OnePlaceFull.WeightedOperator
namespace Q484.OnePlaceFull
open Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

theorem n11Node {M : ℕ → ℕ} {D : ℕ → ℝ} {k d p e len power j : ℕ}
    {α C E A η accuracy η₀ E₀ z K₀ C₀ : ℝ} {initial : ℕ → ℝ}
    (exclude : singleWeightedGridExcluded M D k α p e C E A η accuracy d len power η₀ E₀ z K₀ C₀ initial j) :
    weightedOperatorExcluded M D k α p e C E A η accuracy d len power η₀ E₀ z K₀ C₀ initial j := by
  unfold weightedOperatorExcluded
  intro U u t scale radius F V _ _ _ _ size d₁ m n N ℓ hfield hL fw places hnePlaces
    hs K _ embed hdense _ prime hprime compat hn0 hover hnorm hint
    hunit w hw₀ hweight₀ X _ _ ops out input original originalJoint σ₀ hne X₀ hx₀
    Z₀ hz₀ approx reps hsep hweight shift grid hinj hsize degree x H B₁ δ hH₁ hB hδ hd₁ ho hi hop heval
    hbudget poly samples sampleJoint node
  obtain ⟨G,hG,hG₀,clear₀,height₀⟩ := originalJoint.height
  have data (v : ↥places) (i : V → Fin size) : SliceHeight (samples v.val i) (scale * radius^E) :=
    evalHeight (shift v.val) out input _ (sampleJoint v.val v.property i)
  unfold SliceHeight at data
  choose den hden hcost clear height using data
  exact exclude F V size d₁ m n N ℓ hfield hL fw places hnePlaces
    hs K embed hdense prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    X ops out input G hG clear₀ _ height₀ hG₀ le_rfl σ₀ hne X₀ hx₀ Z₀ hz₀ approx reps hsep hweight 
    shift grid hinj hsize degree x H B₁ δ hH₁ hB hδ hd₁ ho hi hop heval hbudget
    (scale * radius^E) den hden clear height hcost le_rfl node

end Q484.OnePlaceFull
