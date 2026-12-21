import Target

open scoped Matrix

/-- Replace an imperfect final detector by the effective absolute correlation
    `z = 1-b+b*y`. Its squared transverse capacity dominates the original
    detector's capacity. This avoids differentiating the expression. -/
theorem tt_effective_capacity (b y : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ 1-b+b*y ∧ 1-b+b*y ≤ 1 ∧
    b^2*(1-y^2) ≤ 1-(1-b+b*y)^2 := by
  have hbny : 0 ≤ b*(1-y) := mul_nonneg hb (sub_nonneg.mpr hy1)
  have hby : 0 ≤ b*y := mul_nonneg hb hy
  have hcap : 0 ≤ 2*b*(1-b)*(1-y) := by positivity
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith only [hcap]

/-- tt_A squared-product constraint gives a sharp bound on the product of the
    two longitudinal factors, attained at equal absolute correlations. -/
theorem tt_equal_correlation_bound (x z k : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (h : k^2 ≤ (1-x^2)*(1-z^2)) :
    (1+x)*(1+z) ≤ (1+Real.sqrt (1-k))^2 := by
  have hxz0 : 0 ≤ x*z := mul_nonneg hx hz
  have hxz1 : x*z ≤ 1 := calc
    x*z ≤ 1*z := mul_le_mul_of_nonneg_right hx1 hz
    _ = z := one_mul _
    _ ≤ 1 := hz1
  have hkxz : k^2 ≤ (1-x*z)^2 := by nlinarith only [h,sq_nonneg (x-z)]
  have hkxz' : k ≤ 1-x*z := (sq_le_sq₀ hk (sub_nonneg.mpr hxz1)).mp hkxz
  have hb : 1+x*z ≤ 2-k := by linarith only [hkxz']
  have hbsq : (1+x*z)^2 ≤ (2-k)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr hb
  have hsumSq : (x+z)^2 ≤ 4*(1-k) := by
    calc
      (x+z)^2 = (1+x*z)^2 - (1-x^2)*(1-z^2) := by ring
      _ ≤ (2-k)^2-k^2 := sub_le_sub hbsq h
      _ = 4*(1-k) := by ring
  have hs : 0 ≤ Real.sqrt (1-k) := Real.sqrt_nonneg _
  have hss : (Real.sqrt (1-k))^2 = 1-k := Real.sq_sqrt (by linarith)
  have hsum : x+z ≤ 2*Real.sqrt (1-k) := by
    apply (sq_le_sq₀ (by linarith) (by positivity)).mp
    nlinarith only [hsumSq,hss]
  nlinarith only [hkxz',hsum,hss]

/-- The upper tt_probability bound in Appendix tt_A of Carli, Melegari and Solinas,
    with the final measurement bias already optimized. -/
theorem tt_probability_bound (x y b v : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1/4)
    (h : (4*v)^2 ≤ b^2*(1-x^2)*(1-y^2)) :
    (1+x)*(2-b+b*y)/8 ≤ tt_optimalGuess v := by
  obtain ⟨hz,hz1,hcap⟩ := tt_effective_capacity b y hb hb1 hy hy1
  have hxcap : 0 ≤ 1-x^2 := by nlinarith only [hx,hx1,mul_nonneg hx (sub_nonneg.mpr hx1)]
  have hk : (4*v)^2 ≤ (1-x^2)*(1-(1-b+b*y)^2) := by
    calc
      (4*v)^2 ≤ b^2*(1-x^2)*(1-y^2) := h
      _ = (1-x^2)*(b^2*(1-y^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcap hxcap
  have hbnd := tt_equal_correlation_bound x (1-b+b*y) (4*v) hx hx1 hz hz1
    (by linarith) (by linarith) hk
  unfold tt_optimalGuess
  linarith only [hbnd]

/-- tt_A projective final measurement and equal correlations attain the bound
    for every tt_violation in the closed physical interval. -/
theorem tt_probability_bound_attained (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1/4) :
    ∃ x y b : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      (4*v)^2 = b^2*(1-x^2)*(1-y^2) ∧
      (1+x)*(2-b+b*y)/8 = tt_optimalGuess v := by
  let tt_t := Real.sqrt (1-4*v)
  have ht : 0 ≤ tt_t := Real.sqrt_nonneg _
  have hts : tt_t^2 = 1-4*v := Real.sq_sqrt (by linarith)
  have ht1 : tt_t ≤ 1 := (sq_le_sq₀ ht (by norm_num)).mp (by nlinarith only [hts,hv])
  refine ⟨tt_t,tt_t,1,ht,ht1,ht,ht1,by norm_num,le_rfl,?_,?_⟩
  · rw [hts]; ring
  · simp only [tt_optimalGuess, tt_t]
    ring

/-- Norm of the last column of the first physical rotation. -/
theorem tt_u_unit (E : tt_Experiment) (h : tt_Valid E) : tt_normSq (tt_u E) = 1 := by
  have hh := congrArg (fun M : tt_R3 => M 2 2) h.2.1
  simp [Matrix.mul_apply, Fin.sum_univ_three, tt_u, tt_normSq] at hh ⊢
  nlinarith only [hh]

theorem tt_delta_formula (E : tt_Experiment) (s₁ s₃ : Bool) :
    tt_delta E s₁ s₃ = -tt_p1 E s₁ * tt_sign s₁ * tt_sign s₃ * E.b * tt_transverseDot E.w (tt_u E)/2 := by
  cases s₁ <;> cases s₃ <;>
    simp [tt_delta,tt_p123,tt_p12,tt_p13,tt_p1,tt_transition12,tt_transition23,tt_dot3,tt_transverseDot,tt_sign] <;> ring

theorem tt_B_equiv (E : tt_Experiment) : tt_B E ↔ tt_t E 2 = 0 := by
  constructor
  · intro hB
    have h₀ := hB true false
    have h₁ := hB true true
    simp [tt_p123,tt_p12,tt_p23,tt_p1,tt_p2,tt_transition12,tt_transition23,tt_sign,tt_r] at h₀ h₁
    linarith [h₀,h₁]
  · intro ht s₂ s₃
    cases s₂ <;> cases s₃ <;>
      simp [tt_p123,tt_p12,tt_p23,tt_p1,tt_p2,tt_transition12,tt_transition23,tt_sign,tt_r,ht] <;> ring

theorem tt_D_difference (E : tt_Experiment) (s₃ : Bool) :
    (∑ s₁ : Bool, tt_p13 E s₁ s₃) - tt_p3 E s₃ = -tt_sign s₃ * E.b * tt_dot3 E.w (tt_t E)/2 := by
  cases s₃ <;> simp [tt_p13,tt_p1,tt_p3,tt_r,tt_dot3,tt_sign] <;> ring

theorem tt_D_equiv (E : tt_Experiment) : tt_D E ↔ E.b * tt_dot3 E.w (tt_t E) = 0 := by
  constructor
  · intro hD
    have hh := tt_D_difference E true
    rw [hD true, sub_self] at hh
    simp only [tt_sign, ite_true, neg_one_mul] at hh
    linarith only [hh]
  · intro hh s₃
    apply sub_eq_zero.mp
    rw [tt_D_difference]
    calc
      -tt_sign s₃ * E.b * tt_dot3 E.w (tt_t E)/2 = -tt_sign s₃ * (E.b * tt_dot3 E.w (tt_t E))/2 := by ring
      _ = 0 := by simp [hh]

theorem tt_A_difference (E : tt_Experiment) (s₃ : Bool) :
    (∑ s₂ : Bool, tt_p23 E s₂ s₃) - tt_p3 E s₃ = -tt_sign s₃ * E.b * tt_transverseDot E.w (tt_r E)/2 := by
  cases s₃ <;> simp [tt_p23,tt_p2,tt_p3,tt_transition23,tt_dot3,tt_transverseDot,tt_sign] <;> ring

theorem tt_A_equiv (E : tt_Experiment) : tt_A E ↔ E.b * tt_transverseDot E.w (tt_r E) = 0 := by
  constructor
  · intro hA
    have hh := tt_A_difference E true
    rw [hA true, sub_self] at hh
    simp only [tt_sign, ite_true, neg_one_mul] at hh
    linarith only [hh]
  · intro hh s₃
    apply sub_eq_zero.mp
    rw [tt_A_difference]
    calc
      -tt_sign s₃ * E.b * tt_transverseDot E.w (tt_r E)/2 = -tt_sign s₃ * (E.b * tt_transverseDot E.w (tt_r E))/2 := by ring
      _ = 0 := by simp [hh]

/-- The three vanishing NSIT conditions force an unbiased first outcome
    as soon as the omitted intermediate measurement changes the statistics. -/
theorem tt_uniform_first (E : tt_Experiment) (hA : tt_A E) (hB : tt_B E) (hD : tt_D E)
    (hv : 0 < tt_violation E) : E.n 2 = 0 := by
  have ht := (tt_B_equiv E).mp hB
  have hd := (tt_D_equiv E).mp hD
  have ha := (tt_A_equiv E).mp hA
  have hbalance : E.b * tt_transverseDot E.w (tt_r E) =
      E.b * tt_dot3 E.w (tt_t E) + E.n 2 * (E.b * tt_transverseDot E.w (tt_u E)) := by
    unfold tt_transverseDot tt_dot3 tt_r
    rw [ht]
    ring
  rw [hbalance,hd,zero_add] at ha
  have hn := ha
  have hne : E.b * tt_transverseDot E.w (tt_u E) ≠ 0 := by
    intro hh
    have hz (s₁ s₃ : Bool) : tt_delta E s₁ s₃ = 0 := by
      rw [tt_delta_formula]
      calc
        -tt_p1 E s₁ * tt_sign s₁ * tt_sign s₃ * E.b * tt_transverseDot E.w (tt_u E) / 2 =
          (-tt_p1 E s₁ * tt_sign s₁ * tt_sign s₃) * (E.b * tt_transverseDot E.w (tt_u E)) / 2 := by ring
        _ = 0 := by simp [hh]
    simp [tt_violation,hz] at hv
  exact (mul_eq_zero.mp hn).resolve_right hne

theorem tt_uniform_violation (E : tt_Experiment) (hb : 0 ≤ E.b) (hn : E.n 2 = 0) :
    tt_violation E = E.b * |tt_transverseDot E.w (tt_u E)| / 4 := by
  have hh (s₁ s₃ : Bool) : |tt_delta E s₁ s₃| = E.b * |tt_transverseDot E.w (tt_u E)|/4 := by
    rw [tt_delta_formula]
    cases s₁ <;> cases s₃ <;>
      simp [tt_p1,hn,tt_sign,abs_mul,abs_div,abs_of_nonneg hb] <;> ring
  simp [tt_violation,hh]

theorem tt_transverse_capacity (E : tt_Experiment) (h : tt_Valid E) :
    (tt_transverseDot E.w (tt_u E))^2 ≤ (1-(tt_u E 2)^2)*(1-(E.w 2)^2) := by
  have hu := tt_u_unit E h
  have hw := h.2.2.2.1
  unfold tt_normSq at hu hw
  have he₁ : 1-(tt_u E 2)^2 = (tt_u E 0)^2 + (tt_u E 1)^2 := by linarith only [hu]
  have he₂ : 1-(E.w 2)^2 = (E.w 0)^2 + (E.w 1)^2 := by linarith only [hw]
  rw [he₁,he₂]
  unfold tt_transverseDot
  nlinarith only [sq_nonneg (E.w 0 * tt_u E 1 - E.w 1 * tt_u E 0)]

theorem tt_unit_z_bound (v : tt_V3) (h : tt_normSq v = 1) : |v 2| ≤ 1 := by
  unfold tt_normSq at h
  apply abs_le.mpr
  constructor <;> nlinarith only [h,sq_nonneg (v 0),sq_nonneg (v 1)]

theorem tt_model_capacity (E : tt_Experiment) (h : tt_Valid E) (hA : tt_A E) (hB : tt_B E) (hD : tt_D E)
    (hv : 0 < tt_violation E) :
    tt_violation E ≤ 1/4 ∧
      (4*tt_violation E)^2 ≤ E.b^2*(1-|tt_u E 2|^2)*(1-|E.w 2|^2) := by
  have hn := tt_uniform_first E hA hB hD hv
  have hcap := tt_transverse_capacity E h
  have hb := h.2.2.2.2.1
  have hb1 : E.b ≤ 1 := by linarith only [h.2.2.2.2.2,abs_nonneg E.a]
  have hu := tt_unit_z_bound (tt_u E) (tt_u_unit E h)
  have hw := tt_unit_z_bound E.w h.2.2.2.1
  have hxnon : 0 ≤ 1-(tt_u E 2)^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg (tt_u E 2)) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
    rw [sq_abs] at hh
    linarith only [hh]
  have hynon : 0 ≤ 1-(E.w 2)^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg (E.w 2)) (by norm_num : (0:ℝ) ≤ 1)).mpr hw
    rw [sq_abs] at hh
    linarith only [hh]
  have hp : (1-(tt_u E 2)^2)*(1-(E.w 2)^2) ≤ 1 := by
    calc
      _ ≤ 1*(1-(E.w 2)^2) := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (tt_u E 2)]) hynon
      _ ≤ 1 := by nlinarith only [sq_nonneg (E.w 2)]
  have hdot : |tt_transverseDot E.w (tt_u E)| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [sq_abs]
    simpa using hcap.trans hp
  refine ⟨?_,?_⟩
  · rw [tt_uniform_violation E hb hn]
    have hprod : E.b * |tt_transverseDot E.w (tt_u E)| ≤ 1 := by
      calc
        _ ≤ 1*|tt_transverseDot E.w (tt_u E)| := mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
        _ ≤ 1 := by simpa using hdot
    linarith only [hprod]
  · rw [tt_uniform_violation E hb hn]
    simp only [sq_abs]
    calc
      (4*(E.b*|tt_transverseDot E.w (tt_u E)|/4))^2 = E.b^2*(tt_transverseDot E.w (tt_u E))^2 := by
        ring_nf
        simp [sq_abs]
      _ ≤ E.b^2*((1-(tt_u E 2)^2)*(1-(E.w 2)^2)) := mul_le_mul_of_nonneg_left hcap (sq_nonneg _)
      _ = _ := by ring

theorem tt_string_probability_bound (E : tt_Experiment) (h : tt_Valid E)
    (hA : tt_A E) (hB : tt_B E) (hD : tt_D E) (hv : 0 < tt_violation E)
    (s₁ s₂ s₃ : Bool) : tt_p123 E s₁ s₂ s₃ ≤ tt_optimalGuess (tt_violation E) := by
  have hn := tt_uniform_first E hA hB hD hv
  obtain ⟨hv1,hcap⟩ := tt_model_capacity E h hA hB hD hv
  have hb := h.2.2.2.2.1
  have hba := h.2.2.2.2.2
  have hb1 : E.b ≤ 1 := by linarith only [hba,abs_nonneg E.a]
  have hu := tt_unit_z_bound (tt_u E) (tt_u_unit E h)
  have hw := tt_unit_z_bound E.w h.2.2.2.1
  have hbound := tt_probability_bound |tt_u E 2| |E.w 2| E.b (tt_violation E)
    (abs_nonneg _) hu (abs_nonneg _) hw hb hb1 hv.le hv1 hcap
  have hu' := abs_le.mp hu
  have huw := le_abs_self (tt_u E 2)
  have huwn := neg_le_abs (tt_u E 2)
  have hapos := le_abs_self E.a
  have haneg := neg_le_abs E.a
  have hwp := mul_le_mul_of_nonneg_left (le_abs_self (E.w 2)) hb
  have hwn := mul_le_mul_of_nonneg_left (neg_le_abs (E.w 2)) hb
  have hbx := mul_le_mul_of_nonneg_left hw hb
  have h12 : tt_transition12 E s₁ s₂ ≤ (1+|tt_u E 2|)/2 := by
    cases s₁ <;> cases s₂ <;> simp [tt_transition12,tt_sign] <;> linarith only [huw,huwn]
  have h23 : tt_transition23 E s₂ s₃ ≤ (2-E.b+E.b*|E.w 2|)/2 := by
    cases s₂ <;> cases s₃ <;> simp [tt_transition23,tt_sign] <;>
      linarith only [hba,hapos,haneg,hwp,hwn]
  have h23non : 0 ≤ tt_transition23 E s₂ s₃ := by
    cases s₂ <;> cases s₃ <;> simp [tt_transition23,tt_sign] <;>
      linarith only [hba,hapos,haneg,hwp,hwn,hbx]
  have hprod := mul_le_mul h12 h23 h23non (by positivity : 0 ≤ (1+|tt_u E 2|)/2)
  calc
    tt_p123 E s₁ s₂ s₃ = tt_transition12 E s₁ s₂ * tt_transition23 E s₂ s₃ / 2 := by
      simp [tt_p123,tt_p12,tt_p1,hn]
      ring
    _ ≤ (1+|tt_u E 2|)*(2-E.b+E.b*|E.w 2|)/8 := by linarith only [hprod]
    _ ≤ _ := hbound

/-- tt_A rotation with equal consecutive longitudinal correlations. -/
noncomputable def tt_saturating (v : ℝ) : tt_Experiment :=
  let c := Real.sqrt (1-4*v)
  let s := Real.sqrt (4*v)
  { n := 0
    R := !![c,0,s; 0,1,0; -s,0,c]
    w := ![-s,0,c]
    a := 0
    b := 1 }

theorem tt_saturating_valid (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1/4) : tt_Valid (tt_saturating v) := by
  have hc := Real.sq_sqrt (by linarith : 0 ≤ 1-4*v)
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 4*v)
  have hcs : (Real.sqrt (1-4*v))^2 + (Real.sqrt (4*v))^2 = 1 := by linarith only [hc,hs]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · norm_num [tt_saturating,tt_normSq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tt_saturating,Matrix.mul_apply,Fin.sum_univ_three,-Real.sqrt_mul] <;> nlinarith only [hcs]
  · simp [tt_saturating,Matrix.det_fin_three,-Real.sqrt_mul]
    nlinarith only [hcs]
  · simp [tt_saturating,tt_normSq,-Real.sqrt_mul]
    linarith only [hcs]
  · norm_num [tt_saturating]
  · norm_num [tt_saturating]

theorem tt_saturation (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1/4) :
    tt_Valid (tt_saturating v) ∧ tt_A (tt_saturating v) ∧ tt_B (tt_saturating v) ∧ tt_D (tt_saturating v) ∧
      tt_violation (tt_saturating v) = v ∧ tt_p123 (tt_saturating v) true true true = tt_optimalGuess v := by
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 4*v)
  refine ⟨tt_saturating_valid v hv hv1,?_,?_,?_,?_,?_⟩
  · rw [tt_A_equiv]
    simp [tt_saturating,tt_transverseDot,tt_r,tt_t]
  · rw [tt_B_equiv]
    simp [tt_saturating,tt_t]
  · rw [tt_D_equiv]
    simp [tt_saturating,tt_dot3,tt_t]
  · rw [tt_uniform_violation]
    · simp [tt_saturating,tt_transverseDot,tt_u,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),-Real.sqrt_mul]
      nlinarith only [hs]
    · norm_num [tt_saturating]
    · simp [tt_saturating]
  · simp [tt_saturating,tt_p123,tt_p12,tt_p1,tt_transition12,tt_transition23,tt_sign,tt_u,tt_optimalGuess]
    ring

theorem tt_total_probability (E : tt_Experiment) : ∑ s : tt_String3, tt_probability E s = 1 := by
  simp [tt_probability,Fintype.sum_prod_type,tt_p123,tt_p12,tt_p1,tt_transition12,tt_transition23,tt_sign]
  ring

theorem tt_probability_le_guess (E : tt_Experiment) (s : tt_String3) : tt_probability E s ≤ tt_guess E := by
  unfold tt_guess
  exact Finset.le_sup' (f := tt_probability E) (Finset.mem_univ s)

theorem tt_guess_lower (E : tt_Experiment) : 1/8 ≤ tt_guess E := by
  have hh := Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset tt_String3)) => tt_probability_le_guess E s)
  rw [tt_total_probability] at hh
  simp [tt_String3] at hh
  linarith only [hh]

theorem tt_guess_upper (E : tt_Experiment) (h : tt_Valid E) (hA : tt_A E) (hB : tt_B E) (hD : tt_D E)
    (hv : 0 < tt_violation E) : tt_guess E ≤ tt_optimalGuess (tt_violation E) := by
  unfold tt_guess
  apply Finset.sup'_le
  intro s _
  exact tt_string_probability_bound E h hA hB hD hv s.1 s.2.1 s.2.2

theorem tt_guess_positive (E : tt_Experiment) : 0 < tt_guess E := by
  linarith [tt_guess_lower E]

theorem tt_entropy_lower_bound (E : tt_Experiment) (h : tt_Valid E) (hA : tt_A E) (hB : tt_B E) (hD : tt_D E)
    (hv : 0 < tt_violation E) : tt_entropyBound (tt_violation E) ≤ tt_minimumEntropy E := by
  have hlog := Real.log_le_log (tt_guess_positive E) (tt_guess_upper E h hA hB hD hv)
  apply div_le_div_of_nonneg_right (neg_le_neg hlog)
  exact Real.log_nonneg (by norm_num)

theorem tt_entropy_upper_bound (E : tt_Experiment) : tt_minimumEntropy E ≤ 3 := by
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 1/8) (tt_guess_lower E)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : Real.log (1/8 : ℝ) = -3*Real.log 2 := by
    rw [show (1/8 : ℝ) = (2:ℝ)⁻¹ ^ 3 by norm_num,Real.log_pow,Real.log_inv]
    ring
  rw [h8] at hlog
  unfold tt_minimumEntropy
  apply (div_le_iff₀ h2).mpr
  linarith only [hlog]

theorem tt_model_optimal (v : ℝ) (hv : 0 < v) (hv1 : v ≤ 1/4) :
    ∃ E : tt_Experiment, tt_Valid E ∧ tt_A E ∧ tt_B E ∧ tt_D E ∧ tt_violation E = v ∧
      tt_guess E = tt_optimalGuess v ∧ tt_minimumEntropy E = tt_entropyBound v := by
  obtain ⟨h,hA,hB,hD,hvE,hp⟩ := tt_saturation v hv.le hv1
  let E := tt_saturating v
  have hpositive : 0 < tt_violation E := by
    change 0 < tt_violation (tt_saturating v)
    rw [hvE]
    exact hv
  have hupper := tt_guess_upper E h hA hB hD hpositive
  have hlower := tt_probability_le_guess E (true,true,true)
  change tt_p123 E true true true ≤ tt_guess E at hlower
  rw [hp] at hlower
  rw [hvE] at hupper
  have hg := le_antisymm hupper hlower
  exact ⟨E,h,hA,hB,hD,hvE,hg,by simp [tt_minimumEntropy,tt_entropyBound,hg]⟩

theorem tt_maximum_violation_entropy (E : tt_Experiment) (h : tt_Valid E) (hA : tt_A E) (hB : tt_B E) (hD : tt_D E)
    (hv : tt_violation E = 1/4) : tt_minimumEntropy E = 3 := by
  have hlow := tt_entropy_lower_bound E h hA hB hD (by rw [hv]; norm_num)
  rw [hv] at hlow
  have hh : tt_entropyBound (1/4) = 3 := by
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h8 : Real.log (1/8 : ℝ) = -3*Real.log 2 := by
      rw [show (1/8 : ℝ) = (2:ℝ)⁻¹ ^ 3 by norm_num,Real.log_pow,Real.log_inv]
      ring
    norm_num [tt_entropyBound,tt_optimalGuess]
    rw [h8]
    field_simp
  rw [hh] at hlow
  exact le_antisymm (tt_entropy_upper_bound E) hlow

theorem tt_entropy_formula (v : ℝ) : tt_entropyBound v = tt_statedEntropy v := by
  have hp : 0 < 1+Real.sqrt (1-4*v) := by positivity
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have h8 : Real.log (8:ℝ) = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  unfold tt_entropyBound tt_optimalGuess tt_statedEntropy
  rw [Real.log_div (pow_ne_zero _ hp.ne') (by norm_num),Real.log_pow,h8]
  push_cast
  field_simp
  ring

theorem tt_stated_entropy_monotone (v w : ℝ) (hvw : v ≤ w) : tt_statedEntropy v ≤ tt_statedEntropy w := by
  have hs : Real.sqrt (1-4*w) ≤ Real.sqrt (1-4*v) := Real.sqrt_le_sqrt (by linarith)
  have hlog := Real.log_le_log (by positivity : 0 < 1+Real.sqrt (1-4*w))
    (by linarith only [hs] : 1+Real.sqrt (1-4*w) ≤ 1+Real.sqrt (1-4*v))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold tt_statedEntropy
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 2)) hl.le
  linarith only [hh]

theorem tt_stated_entropy_zero : tt_statedEntropy 0 = 1 := by
  have hl : Real.log (2:ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  norm_num [tt_statedEntropy]

theorem tt_exact_uniform_capacity (E : tt_Experiment) (h : tt_Valid E) (hA : tt_A E) (hB : tt_B E) (hD : tt_D E)
    (hv : 0 < tt_violation E) : E.n 2 = 0 ∧ (∀ s, tt_p1 E s = 1/2) ∧
      tt_violation E = E.b*|tt_transverseDot E.w (tt_u E)|/4 ∧
      tt_violation E ≤ E.b*Real.sqrt (1-(tt_u E 2)^2)*Real.sqrt (1-(E.w 2)^2)/4 ∧
      tt_violation E ≤ 1/4 := by
  have hn := tt_uniform_first E hA hB hD hv
  have hb := h.2.2.2.2.1
  have hu := tt_unit_z_bound (tt_u E) (tt_u_unit E h)
  have hw := tt_unit_z_bound E.w h.2.2.2.1
  have hcu := (sq_le_sq₀ (abs_nonneg (tt_u E 2)) (by norm_num : (0:ℝ) ≤ 1)).mpr hu
  have hcw := (sq_le_sq₀ (abs_nonneg (E.w 2)) (by norm_num : (0:ℝ) ≤ 1)).mpr hw
  rw [sq_abs] at hcu hcw
  have hsu := Real.sq_sqrt (by linarith only [hcu] : 0 ≤ 1-(tt_u E 2)^2)
  have hsw := Real.sq_sqrt (by linarith only [hcw] : 0 ≤ 1-(E.w 2)^2)
  have hc := tt_transverse_capacity E h
  have hd : |tt_transverseDot E.w (tt_u E)| ≤ Real.sqrt (1-(tt_u E 2)^2)*Real.sqrt (1-(E.w 2)^2) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,hsu,hsw]
    exact hc
  refine ⟨hn,fun s => by simp [tt_p1,hn],tt_uniform_violation E hb hn,?_,(tt_model_capacity E h hA hB hD hv).1⟩
  rw [tt_uniform_violation E hb hn]
  have hh := mul_le_mul_of_nonneg_left hd hb
  linarith only [hh]

theorem tt_maximal_uniform (E : tt_Experiment) (h : tt_Valid E) (hA : tt_A E) (hB : tt_B E) (hD : tt_D E)
    (hv : tt_violation E = 1/4) : ∀ s : tt_String3, tt_probability E s = 1/8 := by
  have hpos : 0 < tt_violation E := by rw [hv]; norm_num
  have hu (s : tt_String3) : tt_probability E s ≤ 1/8 := by
    have hh := tt_string_probability_bound E h hA hB hD hpos s.1 s.2.1 s.2.2
    rw [hv] at hh
    norm_num [tt_probability,tt_optimalGuess] at hh ⊢
    exact hh
  have hsum : (∑ s : tt_String3, (1/8 - tt_probability E s)) = 0 := by
    rw [Finset.sum_sub_distrib,tt_total_probability]
    norm_num [tt_String3]
  intro s
  have hle := Finset.single_le_sum (f := fun i : tt_String3 => 1/8-tt_probability E i)
    (fun i _ => sub_nonneg.mpr (hu i)) (Finset.mem_univ s)
  rw [hsum] at hle
  linarith only [hle,hu s]

theorem tt_source_main :
    (∀ E, tt_Valid E → tt_A E → tt_B E → tt_D E → 0 < tt_violation E →
      tt_guess E ≤ tt_optimalGuess (tt_violation E) ∧ tt_statedEntropy (tt_violation E) ≤ tt_minimumEntropy E) ∧
    (∀ v : ℝ, 0 < v → v ≤ 1/4 → ∃ E, tt_Valid E ∧ tt_A E ∧ tt_B E ∧ tt_D E ∧ tt_violation E = v ∧
      tt_guess E = tt_optimalGuess v ∧ tt_minimumEntropy E = tt_statedEntropy v) := by
  constructor
  · intro E h hA hB hD hv
    refine ⟨tt_guess_upper E h hA hB hD hv,?_⟩
    rw [← tt_entropy_formula]
    exact tt_entropy_lower_bound E h hA hB hD hv
  · intro v hv hv1
    obtain ⟨E,h,hA,hB,hD,hv',hg,he⟩ := tt_model_optimal v hv hv1
    rw [tt_entropy_formula] at he
    exact ⟨E,h,hA,hB,hD,hv',hg,he⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro E h ha hb hd hv
  exact ⟨tt_maximal_uniform E h ha hb hd hv,tt_maximum_violation_entropy E h ha hb hd hv⟩
