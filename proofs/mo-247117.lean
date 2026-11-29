import OMAStatements.S_mo_247117

open Set Filter Topology

namespace OMA.S_mo_247117.Proof

noncomputable section

def w (i : ℕ) : ℝ := (1/2 : ℝ)^i

theorem wpos (i : ℕ) : 0 < w i := by unfold w; positivity
theorem ws : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
theorem wsum : ∑' i, w i = 2 := by
  unfold w
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

def term (Q : ℕ → ℝ) (t : ℝ) (i : ℕ) := w i * (|t-Q i| - |Q i|)
def G (Q : ℕ → ℝ) (t : ℝ) := ∑' i, term Q t i
def H (Q : ℕ → ℝ) (t : ℝ) := 1 - 3*|t| - G Q t

theorem termLip (Q : ℕ → ℝ) (t u : ℝ) (i : ℕ) :
    |term Q t i - term Q u i| ≤ w i * |t-u| := by
  unfold term
  rw [← mul_sub,abs_mul,abs_of_pos (wpos i)]
  apply mul_le_mul_of_nonneg_left _ (wpos i).le
  have h := abs_abs_sub_abs_le_abs_sub (t-Q i) (u-Q i)
  simpa only [sub_sub_sub_cancel_right] using h

theorem ts (Q : ℕ → ℝ) (t : ℝ) : Summable (term Q t) := by
  apply (ws.mul_right |t|).of_norm_bounded
  intro i
  simpa [term,Real.norm_eq_abs] using termLip Q t 0 i

theorem gLip (Q : ℕ → ℝ) (t u : ℝ) : |G Q t - G Q u| ≤ 2 * |t-u| := by
  have h := ((ts Q t).sub (ts Q u)).norm
  calc
    _ = ‖∑' i, (term Q t i - term Q u i)‖ := by rw [(ts Q t).tsum_sub (ts Q u),Real.norm_eq_abs]; rfl
    _ ≤ _ := norm_tsum_le_tsum_norm h
    _ ≤ ∑' i, w i * |t-u| := h.tsum_le_tsum (fun i ↦ termLip Q t u i) (ws.mul_right _)
    _ = _ := by rw [tsum_mul_right,wsum]

theorem hlip (Q : ℕ → ℝ) (t u : ℝ) : |H Q t - H Q u| ≤ 5 * |t-u| := by
  have h1 := abs_le.mp (gLip Q t u)
  have h2 := abs_le.mp (abs_abs_sub_abs_le_abs_sub t u)
  unfold H
  apply abs_le.mpr
  constructor <;> linarith

theorem hc (Q : ℕ → ℝ) : Continuous (H Q) := by
  have h : LipschitzWith 5 (H Q) := .of_dist_le_mul (by
    intro t u; simpa [Real.dist_eq] using hlip Q t u)
  exact h.continuous

theorem hz (Q : ℕ → ℝ) : H Q 0 = 1 := by simp [H,G,term]
theorem hub (Q : ℕ → ℝ) (t : ℝ) : H Q t ≤ 1 - |t| := by
  have h := (abs_le.mp (gLip Q t 0)).1
  simp [G,term] at h
  unfold H G term
  linarith

theorem abs_combo (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a*x+b*y| ≤ a*|x| + b*|y| := by
  simpa [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)

theorem conc (Q : ℕ → ℝ) (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*H Q x + b*H Q y ≤ H Q (a*x+b*y) := by
  have ht (i : ℕ) : term Q (a*x+b*y) i ≤ a * term Q x i + b * term Q y i := by
    have e : a*x+b*y-Q i = a*(x-Q i)+b*(y-Q i) := by nlinarith only [congrArg (fun z ↦ z*Q i) hab]
    have h := abs_combo a b (x-Q i) (y-Q i) ha hb
    unfold term
    rw [e]
    calc
      _ ≤ w i * (a*|x-Q i| + b*|y-Q i| - |Q i|) := mul_le_mul_of_nonneg_left (by linarith) (wpos i).le
      _ = _ := by linear_combination w i * |Q i| * hab
  have h := (ts Q _).tsum_le_tsum ht (((ts Q x).mul_left a).add ((ts Q y).mul_left b))
  rw [((ts Q x).mul_left a).tsum_add ((ts Q y).mul_left b),tsum_mul_left,tsum_mul_left] at h
  change G Q (a*x+b*y) ≤ a*G Q x + b*G Q y at h
  unfold H
  linarith [abs_combo a b x y ha hb]

theorem dent (Q : ℕ → ℝ) (m : ℕ) (s : ℝ) (hs : 0 < s) :
    2 * w m * s ≤ 2*H Q (Q m) - H Q (Q m+s) - H Q (Q m-s) := by
  let t := Q m
  have triangle (c : ℝ) : 2*|t-c| ≤ |t+s-c| + |t-s-c| := by
    have h := abs_add_le (t+s-c) (t-s-c)
    rw [show t+s-c+(t-s-c) = 2*(t-c) by ring,abs_mul] at h
    simpa using h
  let f (i : ℕ) := term Q (t+s) i + term Q (t-s) i - 2*term Q t i
  have nonneg (i : ℕ) : 0 ≤ f i := by
    dsimp [f,term]
    nlinarith only [mul_nonneg (wpos i).le (sub_nonneg.mpr (triangle (Q i)))]
  have fm : f m = 2*w m*s := by simp [f,term,t,abs_of_pos hs]; ring
  have hf := ((ts Q (t+s)).add (ts Q (t-s))).sub ((ts Q t).mul_left 2)
  have lb := hf.le_tsum m (fun i _ ↦ nonneg i)
  change f m ≤ ∑' i, (term Q (t+s) i + term Q (t-s) i - 2*term Q t i) at lb
  rw [fm,((ts Q _).add (ts Q _)).tsum_sub ((ts Q _).mul_left 2),(ts Q _).tsum_add (ts Q _),tsum_mul_left] at lb
  change 2*w m*s ≤ G Q (t+s) + G Q (t-s) - 2*G Q t at lb
  change _ ≤ 2*H Q t - H Q (t+s) - H Q (t-s)
  unfold H
  have h := triangle 0
  simp only [sub_zero] at h
  linarith


def lens (Q : ℕ → ℝ) : Set (ℝ × ℝ) := {p | |p.2| < H Q p.1}

theorem lensOpen (Q : ℕ → ℝ) : IsOpen (lens Q) :=
  isOpen_lt continuous_snd.abs ((hc Q).comp continuous_fst)

theorem lensConv (Q : ℕ → ℝ) : Convex ℝ (lens Q) := by
  intro x hx y hy a b ha hb hab
  change |x.2| < H Q x.1 at hx
  change |y.2| < H Q y.1 at hy
  change |a*x.2+b*y.2| < H Q (a*x.1+b*y.1)
  apply (abs_combo a b x.2 y.2 ha hb).trans_lt
  apply lt_of_lt_of_le _ (conc Q a b x.1 y.1 ha hb hab)
  rcases ha.eq_or_lt with rfl|ha
  · simp_all
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha) (mul_le_mul_of_nonneg_left hy.le hb)

theorem lensBound (Q : ℕ → ℝ) : Bornology.IsBounded (lens Q) := by
  apply (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset
  intro p hp
  change |p.2| < H Q p.1 at hp
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  simp only [Real.norm_eq_abs]
  have h := hub Q p.1
  constructor <;> linarith [abs_nonneg p.1,abs_nonneg p.2]

def graph (Q : ℕ → ℝ) (e t : ℝ) : ℝ × ℝ := (t,e * H Q t)

theorem graphC (Q : ℕ → ℝ) (e : ℝ) : Continuous (graph Q e) :=
  continuous_id.prodMk (continuous_const.mul (hc Q))

theorem onBoundary (Q : ℕ → ℝ) (e : ℝ) (he : |e|=1) (t : ℝ) (ht : 0 < H Q t) :
    graph Q e t ∈ frontier (lens Q) := by
  rw [frontier,(lensOpen Q).interior_eq]
  refine ⟨Metric.mem_closure_iff.mpr ?_,?_⟩
  · intro δ hδ
    let u := min (H Q t) δ / 2
    have hu : 0 < u := by dsimp [u]; positivity
    have hu1 : u < H Q t := by dsimp [u]; linarith [min_le_left (H Q t) δ]
    have hu2 : u < δ := by dsimp [u]; linarith [min_le_right (H Q t) δ]
    refine ⟨(t,e*(H Q t-u)),?_,?_⟩
    · change |e*(H Q t-u)| < H Q t
      rw [abs_mul,he,one_mul,abs_of_pos (by linarith)]
      linarith
    · rw [Prod.dist_eq,max_lt_iff]
      refine ⟨by simpa [graph] using hδ,?_⟩
      change |e*H Q t-e*(H Q t-u)| < δ
      rw [show e*H Q t-e*(H Q t-u) = e*u by ring,abs_mul,he,one_mul,abs_of_pos hu]
      exact hu2
  · change ¬ |e*H Q t| < H Q t
    simp [abs_mul,he,abs_of_pos ht]

theorem corner (v : ℝ → ℝ) (q c : ℝ) (hcpos : 0 < c) (hv : Continuous v)
    (lip : ∀ t, |v t-v q| ≤ 5*|t-q|)
    (bend : ∀ s > 0, 2*c*s ≤ |v (q+s)+v (q-s)-2*v q|)
    (r : ℝ × ℝ → ℝ) (L : (ℝ × ℝ) →L[ℝ] ℝ) (dr : HasFDerivAt r L (q,v q))
    (vanish : ∀ᶠ t in 𝓝 q, r (t,v t) = 0) : L = 0 := by
  let A := L (1,0)
  let B := L (0,1)
  have lin (x y : ℝ) : L (x,y) = x*A + y*B := by
    have e : (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) := by ext <;> simp
    rw [e,map_add,map_smul,map_smul]
    rfl
  have zeroAt := vanish.self_of_nhds
  have est (ε : ℝ) (hε : 0 < ε) : ∃ s > 0,
      |s*A + (v (q+s) - v q)*B| ≤ 5*ε*s ∧
      |(-s)*A + (v (q-s) - v q)*B| ≤ 5*ε*s := by
    have bound := (hasFDerivAt_iff_isLittleO.mp dr).bound hε
    have cv : Continuous (fun t : ℝ ↦ (t,v t)) := continuous_id.prodMk hv
    have near := cv.continuousAt.tendsto.eventually bound
    have all : ∀ᶠ t in 𝓝 q, |(t-q)*A + (v t-v q)*B| ≤ 5*ε*|t-q| := by
      filter_upwards [near,vanish] with t ht hz
      change ‖r (t,v t) - r (q,v q) - L (t-q,v t-v q)‖ ≤ ε * ‖(t-q,v t-v q)‖ at ht
      rw [hz,zeroAt,sub_self,zero_sub,norm_neg,Real.norm_eq_abs,lin,Prod.norm_def] at ht
      simp only [Real.norm_eq_abs] at ht
      have d : max |t-q| |v t-v q| ≤ 5*|t-q| := max_le (by linarith [abs_nonneg (t-q)]) (lip t)
      exact ht.trans (by nlinarith only [mul_le_mul_of_nonneg_left d hε.le])
    obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp all
    let s := δ/2
    have hs : 0 < s := by dsimp [s]; positivity
    have hs' : s < δ := by dsimp [s]; linarith
    have plus := hh (y := q+s) (by simpa [Real.dist_eq,abs_of_pos hs] using hs')
    have minus := hh (y := q-s) (by simpa [Real.dist_eq,abs_of_pos hs] using hs')
    exact ⟨s,hs,by simpa [abs_of_pos hs] using plus,by simpa [abs_of_pos hs] using minus⟩
  have bzero : B = 0 := by
    by_contra hb
    have bp := abs_pos.mpr hb
    obtain ⟨s,hs,h1,h2⟩ := est (|B| * c/10) (by positivity)
    let z := v (q+s)+v (q-s)-2*v q
    have large : 2*c*s*|B| ≤ |z*B| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (bend s hs) bp.le
    have small : |z*B| ≤ 5*(|B| * c/10)*s + 5*(|B| * c/10)*s := by
      rw [show z*B = (s*A+(v (q+s)-v q)*B) + ((-s)*A+(v (q-s)-v q)*B) by dsimp [z]; ring]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    nlinarith only [large.trans small,mul_pos (mul_pos bp hcpos) hs]
  have azero : A = 0 := by
    by_contra ha
    have ap := abs_pos.mpr ha
    obtain ⟨s,hs,h1,-⟩ := est (|A|/10) (by positivity)
    simp [bzero,abs_mul,abs_of_pos hs] at h1
    nlinarith only [h1,mul_pos ap hs]
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  simp [lin,azero,bzero]

end
end OMA.S_mo_247117.Proof

open OMA.S_mo_247117.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247117.main) := by
  intro universal
  obtain ⟨seq,hseq⟩ := exists_surjective_nat ℚ
  let Q (i : ℕ) := (seq i : ℝ)
  have h₀ : ((0,0) : ℝ × ℝ) ∈ lens Q := by change |(0:ℝ)| < H Q 0; rw [hz]; norm_num
  obtain ⟨p,hp,U,hU,hpU,r,hr,-,zero,regular⟩ :=
    universal (ℝ × ℝ) (lens Q) ⟨_,h₀⟩ (lensOpen Q) (lensBound Q) (lensConv Q)
  have edge : |p.2| = H Q p.1 := frontier_lt_subset_eq continuous_snd.abs ((hc Q).comp continuous_fst) hp
  let e : ℝ := if 0 ≤ p.2 then 1 else -1
  have he : |e| = 1 := by dsimp [e]; split <;> norm_num
  have center : graph Q e p.1 = p := by
    ext
    · rfl
    · change e * H Q p.1 = p.2
      rw [← edge]
      dsimp [e]; split <;> rename_i h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
  let V := (graph Q e) ⁻¹' U
  have vo : IsOpen V := hU.preimage (graphC Q e)
  have pV : p.1 ∈ V := by change graph Q e p.1 ∈ U; rwa [center]
  obtain ⟨z,hzV,hzD⟩ := mem_closure_iff.mp hp.1 (Prod.fst ⁻¹' V) (vo.preimage continuous_fst) pV
  change |z.2| < H Q z.1 at hzD
  let J := V ∩ {t | 0 < H Q t}
  have jo : IsOpen J := vo.inter (isOpen_lt continuous_const (hc Q))
  have jn : J.Nonempty := ⟨z.1,hzV,lt_of_le_of_lt (abs_nonneg _) hzD⟩
  obtain ⟨a,ha⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open jo jn
  obtain ⟨m,hm⟩ := hseq a
  let q := Q m
  have hq : q ∈ J := by simpa [q,Q,hm] using ha
  let v (t : ℝ) := e * H Q t
  let P : ℝ × ℝ := (q,v q)
  have bdy := onBoundary Q e he q hq.2
  have hPU : P ∈ U := hq.1
  have df := (((hr 1).differentiableOn (by norm_num)) P hPU).differentiableAt (hU.mem_nhds hPU)
  apply regular P ⟨hPU,bdy⟩
  refine corner v q (w m) (wpos m) (continuous_const.mul (hc Q)) ?_ ?_ r _ df.hasFDerivAt ?_
  · intro t
    dsimp [v]
    rw [← mul_sub,abs_mul,he,one_mul]
    exact hlip Q t q
  · intro s hs
    have h := dent Q m s hs
    change 2*w m*s ≤ |e*H Q (q+s)+e*H Q (q-s)-2*(e*H Q q)|
    rw [show e*H Q (q+s)+e*H Q (q-s)-2*(e*H Q q) = e * -(2*H Q q-H Q (q+s)-H Q (q-s)) by ring,
      abs_mul,he,one_mul,abs_neg]
    exact h.trans (le_abs_self _)
  · filter_upwards [jo.mem_nhds hq] with t ht
    exact (zero _ ht.1).mp (onBoundary Q e he t ht.2)
