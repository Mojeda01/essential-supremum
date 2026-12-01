import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open MeasureTheory Filter Topology
open scoped ENNReal

namespace InfimalCocycle

variable {Ω α : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- `g` is an `m`-measurable essential supremum of the family `F` under `P`. -/
structure IsEssSup (P : Measure Ω) (m : MeasurableSpace Ω) (F : α → Ω → ℝ≥0∞)
    (g : Ω → ℝ≥0∞) : Prop where
  measurable : Measurable[m] g
  le : ∀ i, F i ≤ᵐ[P] g
  least : ∀ h : Ω → ℝ≥0∞, (∀ i, F i ≤ᵐ[P] h) → g ≤ᵐ[P] h

namespace IsEssSup

variable {m : MeasurableSpace Ω} {F : α → Ω → ℝ≥0∞} {g g' : Ω → ℝ≥0∞}

/-- The essential supremum is unique up to a.s. equality. -/
lemma ae_eq (hg : IsEssSup P m F g) (hg' : IsEssSup P m F g') : g =ᵐ[P] g' :=
  (hg.least g' hg'.le).antisymm (hg'.least g hg.le)

/-- A measurable modification of an essential supremum is an essential supremum. -/
lemma congr (hg : IsEssSup P m F g) (hm : Measurable[m] g') (h : g =ᵐ[P] g') :
    IsEssSup P m F g' :=
  ⟨hm, fun i => (hg.le i).trans h.le, fun k hk => h.symm.le.trans (hg.least k hk)⟩

/-- Essential suprema of families that agree member-wise a.s. coincide. -/
lemma congr_family {G : α → Ω → ℝ≥0∞} (hFG : ∀ i, F i =ᵐ[P] G i) (hg : IsEssSup P m F g) :
    IsEssSup P m G g :=
  ⟨hg.measurable, fun i => (hFG i).symm.le.trans (hg.le i),
    fun h hh => hg.least h fun i => (hFG i).le.trans (hh i)⟩

end IsEssSup

/-- `g` is an `m`-measurable essential infimum of the family `F` under `P`. -/
structure IsEssInf (P : Measure Ω) (m : MeasurableSpace Ω) (F : α → Ω → ℝ≥0∞)
    (g : Ω → ℝ≥0∞) : Prop where
  measurable : Measurable[m] g
  ge : ∀ i, g ≤ᵐ[P] F i
  greatest : ∀ h : Ω → ℝ≥0∞, (∀ i, h ≤ᵐ[P] F i) → h ≤ᵐ[P] g

/-- The essential infimum is unique up to a.s. equality. -/
lemma IsEssInf.ae_eq {m : MeasurableSpace Ω} {F : α → Ω → ℝ≥0∞} {g g' : Ω → ℝ≥0∞}
    (hg : IsEssInf P m F g) (hg' : IsEssInf P m F g') : g =ᵐ[P] g' :=
  (hg'.greatest g hg.ge).antisymm (hg.greatest g' hg'.ge)

section Existence

variable {m : MeasurableSpace Ω} {F : α → Ω → ℝ≥0∞}

/-- Pointwise supremum over an index set `J`. -/
noncomputable def supOn (F : α → Ω → ℝ≥0∞) (J : Set α) : Ω → ℝ≥0∞ :=
  fun ω => ⨆ j ∈ J, F j ω

/-- The functional minimized in the construction. -/
noncomputable def supVal (P : Measure Ω) (F : α → Ω → ℝ≥0∞) (J : Set α) : ℝ≥0∞ :=
  ∫⁻ ω, (1 + supOn F J ω)⁻¹ ∂P

lemma supOn_mono {J J' : Set α} (h : J ⊆ J') : supOn F J ≤ supOn F J' :=
  fun _ => biSup_mono h

lemma supVal_anti {J J' : Set α} (h : J ⊆ J') : supVal P F J' ≤ supVal P F J :=
  lintegral_mono fun ω => ENNReal.inv_le_inv.2 (by gcongr; exact supOn_mono h ω)

/-- **Existence of the essential supremum**, as the pointwise supremum over a countable
subfamily. -/
theorem exists_countable_isEssSup [IsFiniteMeasure P] (hm : m ≤ m0)
    (hF : ∀ i, Measurable[m] (F i)) : ∃ J : Set α, J.Countable ∧ IsEssSup P m F (supOn F J) := by
  classical
  set T : Set ℝ≥0∞ := supVal P F '' {J | J.Countable} with hT
  have hTne : T.Nonempty := ⟨_, ∅, Set.countable_empty, rfl⟩
  obtain ⟨u, -, hu_lim, hu_mem⟩ := exists_seq_tendsto_sInf hTne (OrderBot.bddBelow T)
  choose J hJc hJv using hu_mem
  set J₀ := ⋃ n, J n with hJ₀
  have hJ₀c : J₀.Countable := Set.countable_iUnion hJc
  -- `J₀` minimizes `supVal` among countable index sets.
  have hmin : ∀ J' : Set α, J'.Countable → supVal P F J₀ ≤ supVal P F J' := by
    intro J' hJ'
    have h1 : supVal P F J₀ ≤ sInf T := ge_of_tendsto' hu_lim fun n => by
      rw [← hJv n]; exact supVal_anti (Set.subset_iUnion J n)
    exact h1.trans (sInf_le ⟨J', hJ', rfl⟩)
  have hmeas : ∀ J : Set α, J.Countable → Measurable[m] (supOn F J) :=
    fun J hJ => Measurable.biSup J hJ fun i _ => hF i
  refine ⟨J₀, hJ₀c, hmeas _ hJ₀c, fun i => ?_, fun h hh => ?_⟩
  · -- Upper bound: adding `i` to `J₀` does not change the supremum a.s.
    set J' := insert i J₀
    have hJ'c : J'.Countable := hJ₀c.insert i
    have hle : (fun ω => (1 + supOn F J' ω)⁻¹) ≤ᵐ[P] fun ω => (1 + supOn F J₀ ω)⁻¹ :=
      ae_of_all _ fun ω =>
        ENNReal.inv_le_inv.2 (by gcongr; exact supOn_mono (Set.subset_insert i J₀) ω)
    have hfin : ∫⁻ ω, (1 + supOn F J' ω)⁻¹ ∂P ≠ ∞ := by
      refine ne_top_of_le_ne_top (measure_ne_top P Set.univ) ?_
      calc ∫⁻ ω, (1 + supOn F J' ω)⁻¹ ∂P ≤ ∫⁻ _, 1 ∂P :=
            lintegral_mono fun ω => ENNReal.inv_le_one.2 le_self_add
        _ = P Set.univ := lintegral_one
    have hmeas0 : AEMeasurable (fun ω => (1 + supOn F J₀ ω)⁻¹) P :=
      (((hmeas J₀ hJ₀c).mono hm le_rfl).const_add 1).inv.aemeasurable
    have heq := ae_eq_of_ae_le_of_lintegral_le hle hfin hmeas0 (hmin J' hJ'c)
    filter_upwards [heq] with ω hω
    have hsup : supOn F J' ω = supOn F J₀ ω :=
      (ENNReal.add_right_inj ENNReal.one_ne_top).1 (inv_inj.1 hω)
    calc F i ω ≤ supOn F J' ω := le_biSup (fun j => F j ω) (Set.mem_insert i J₀)
      _ = supOn F J₀ ω := hsup
  · -- Least: an a.s. upper bound dominates the countable supremum a.s.
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ J₀, F j ω ≤ h ω := (ae_ball_iff hJ₀c).2 fun j _ => hh j
    filter_upwards [hall] with ω hω
    exact iSup₂_le hω

/-- **Existence of the essential supremum** of a family of `m`-measurable random variables. -/
theorem exists_isEssSup [IsFiniteMeasure P] (hm : m ≤ m0) (hF : ∀ i, Measurable[m] (F i)) :
    ∃ g, IsEssSup P m F g :=
  let ⟨_, _, hJ⟩ := exists_countable_isEssSup hm hF
  ⟨_, hJ⟩

end Existence

end InfimalCocycle
