import ZilberPink.RiemannCoverTest

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

def coord (A : PlaneAtlas Ω) (t : ℂ) : Ω → ℂ := fun y => A.proj y - t

theorem coord_field (A : PlaneAtlas Ω) (t : ℂ) : Field A (coord A t) :=
  (Field.proj A).sub (Field.const t)

theorem W_coord (A : PlaneAtlas Ω) (t : ℂ) : W A plus (coord A t) = 0 := by
  have hc : W A plus (fun _ => t) = 0 := funext fun _ => W_local _ .rfl
  change W A plus (A.proj - fun _ => t) = _
  rw [W_sub _ (Field.proj A) (Field.const t),W_plus_proj,hc,sub_zero]

def divide (A : PlaneAtlas Ω) (f : Ω → ℂ) (t : ℂ) := f / coord A t

def Away (A : PlaneAtlas Ω) (f : Ω → ℂ) (t : ℂ) := t ∉ A.proj '' tsupport f

variable {t : ℂ}

theorem support_divide (A : PlaneAtlas Ω) (f : Ω → ℂ) (t : ℂ) :
    tsupport (divide A f t) ⊆ tsupport f :=
  closure_mono fun _ hx he => hx (by simp [divide,he])

theorem Away.mono (h : Away A f t) (hg : tsupport g ⊆ tsupport f) : Away A g t :=
  fun he => h (image_mono hg he)

theorem Away.zero (h : Away A f t) {x : Ω} (hx : A.proj x = t) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hy => h ⟨x,hy,hx⟩)

theorem Away.near (h : Away A f t) (hc : HasCompactSupport f) :
    ∀ᶠ z in 𝓝 t, Away A f z := (hc.image A.cont).isClosed.isOpen_compl.mem_nhds h

theorem Away.cancel (h : Away A f t) : coord A t * divide A f t = f := by
  funext x
  change (A.proj x - t) * (f x / (A.proj x - t)) = f x
  by_cases he : A.proj x = t
  · simp [h.zero he]
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr he)

theorem Away.test (h : Away A f t) (hf : f ∈ tests A) : divide A f t ∈ tests A := by
  refine ⟨fun x => ?_,hf.2.of_isClosed_subset (isClosed_tsupport _) (support_divide A f t)⟩
  by_cases he : A.proj x = t
  · have ht : (A.chart x).lift (A.proj x) ∉ tsupport (divide A f t) := by
      rw [(A.chart x).recover (A.mem x)]
      exact fun hn => h ⟨x,support_divide A f t hn,he⟩
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.mp ht).comp_tendsto (A.chart x).cont.continuousAt)
  have hn : (coord A t ∘ (A.chart x).lift) (A.proj x) ≠ 0 := by
    simpa [coord,(A.chart x).recover (A.mem x)] using sub_ne_zero.mpr he
  unfold divide
  rw [div_eq_mul_inv]
  exact (hf.1 x).mul ((coord_field A t x).inv hn)

theorem Away.W_divide (h : Away A f t) (hf : f ∈ tests A) :
    W A plus (divide A f t) = divide A (W A plus f) t := by
  have he := W_mul plus (coord_field A t) (h.test hf).1
  rw [h.cancel,W_coord,zero_mul,zero_add] at he
  funext x
  by_cases ht : A.proj x = t
  · rw [(h.mono ((support_W plus).trans (support_divide A f t))).zero ht]
    simp [divide,coord,ht]
  exact (eq_div_iff (sub_ne_zero.mpr ht)).mpr ((mul_comm _ _).trans (congrFun he x).symm)

end
end ZilberPink.RiemannCover
