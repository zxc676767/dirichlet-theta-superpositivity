import DirichletTheta

/-!
  Audit.lean
  Prints the axiom footprint of every main theorem in `DirichletTheta`.
  Every theorem must depend ONLY on standard constructive core axioms
  (at most `[propext, Quot.sound]` — ZERO `sorryAx`, ZERO `Classical.choice`,
  ZERO `Lean.ofReduceBool`).
-/

#print axioms DirichletTheta.square_minus_one_ge_three_mul
#print axioms DirichletTheta.rational_e_cubed_gt_19
#print axioms DirichletTheta.geom_sum_19_identity
#print axioms DirichletTheta.tail_bound_kappa0
#print axioms DirichletTheta.tail_bound_kappa0_half
#print axioms DirichletTheta.arith_geom_sum_19_identity
#print axioms DirichletTheta.tail_bound_kappa1
#print axioms DirichletTheta.tail_bound_kappa1_half
#print axioms DirichletTheta.theta_cutoff_lower_margin
#print axioms DirichletTheta.bernoulli_nat
#print axioms DirichletTheta.bernoulli_doubling
#print axioms DirichletTheta.bernoulli_iterated_doubling
#print axioms DirichletTheta.polylog_threshold_scaling
#print axioms DirichletTheta.polylog_even_scaling
#print axioms DirichletTheta.polylog_overtaking
#print axioms DirichletTheta.bernoulli_exponential_domination
#print axioms DirichletTheta.signed_moment_eventual_positivity
#print axioms DirichletTheta.signed_moment_eventual_monotonicity
#print axioms DirichletTheta.discrete_cauchy_schwarz_identity
#print axioms DirichletTheta.discrete_log_convexity_cauchy_schwarz
#print axioms DirichletTheta.perturbed_signed_log_convexity
#print axioms DirichletTheta.signed_moment_eventual_log_convexity_polylog
#print axioms DirichletTheta.ztp_monotonicity_criterion
